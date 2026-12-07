// Recover Metrowerks CodeWarrior C++ symbols and signatures.
//@category Demangler

import ghidra.app.script.GhidraScript;
import ghidra.app.services.DataTypeManagerService;
import ghidra.program.model.data.*;
import ghidra.program.model.listing.*;
import ghidra.program.model.symbol.*;
import java.util.*;
import ghidra.app.decompiler.*;
import ghidra.program.model.pcode.*;

public class CodeWarriorDemangle extends GhidraScript {
    private static final SourceType SRC = SourceType.ANALYSIS;
    private DataTypeManager dtm;
    private SymbolTable st;
    private final Set<List<String>> classes = new HashSet<>();
    private record T(char kind, String code, List<String> path, T child, int count, List<T> args, boolean varargs) {}
    private record Sig(String name, List<String> scope, String quals, List<T> args, T ret, boolean varargs, boolean member) {}
    private record Work(Function f, String original, Sig sig) {}
    private static final Map<String,String> OPS = new HashMap<>();
    static {
        String[] keys = "nw dl n wa dla pl mi ml dv md er ad or co nt as lt gt apl ami amu adv amd aer aad aor ls rs als ars eq ne le ge aa oo pp mm cl vc rf cm".replace("n wa", "nwa").split(" ");
        String[] vals = {"new","delete","new[]","delete[]","+","-","*","/","%","^","&","|","~","!","=","<",">","+=","-=","*=","/=","%=","^=","&=","|=","<<",">>","<<=",">>=","==","!=","<=",">=","&&","||","++","--","()","[]","->",","};
        for(int i=0;i<keys.length;i++) OPS.put(keys[i],vals[i]);
    }
    private static T primitive(String code) { return new T('p',code,List.of(),null,0,List.of(),false); }
    private static class Parser {
        final String s; int i; boolean variadic;
        Parser(String s) { this.s=s; }
        char peek() { return i<s.length()?s.charAt(i):'\0'; }
        char take() { if(i>=s.length()) throw new IllegalArgumentException("unexpected end"); return s.charAt(i++); }
        int number() { int start=i; while(Character.isDigit(peek())) i++; if(start==i) throw new IllegalArgumentException("expected number"); return Integer.parseInt(s.substring(start,i)); }
        String name() { int n=number(); if(n<=0 || n>s.length()-i) throw new IllegalArgumentException("bad name length"); String r=s.substring(i,i+n); i+=n; return decodeTemplate(r); }
        List<String> path() { int n=1; if(peek()=='Q') { take(); n=take()-'0'; if(peek()=='_') take(); } if(n<1||n>9) throw new IllegalArgumentException("bad scope count"); List<String> r=new ArrayList<>(); while(n-->0) r.add(name()); return List.copyOf(r); }
        T type() {
            char c=peek();
            if(Character.isDigit(c)||c=='Q') return new T('n',null,path(),null,0,List.of(),false);
            take();
            if("PRCV".indexOf(c)>=0) return new T(c,null,List.of(),type(),0,List.of(),false);
            if(c=='A') { int n=number(); if(n<=0||take()!='_') throw new IllegalArgumentException("bad array"); return new T(c,null,List.of(),type(),n,List.of(),false); }
            if(c=='F') { List<T> a=args(); boolean v=variadic; if(take()!='_') throw new IllegalArgumentException("missing return"); return new T(c,null,List.of(),type(),0,a,v); }
            String k=String.valueOf(c);
            if(c=='U'||c=='S') k+=take();
            if(!Set.of("v","b","c","Uc","Sc","s","Us","Ss","i","Ui","Si","l","Ul","Sl","x","Ux","Sx","f","d","r","w").contains(k)) throw new IllegalArgumentException("unsupported type "+k);
            return primitive(k);
        }
        List<T> args() { List<T> a=new ArrayList<>(); boolean v=false; while(peek()!='\0'&&peek()!='_') { if(peek()=='e') { take(); v=true; break; } a.add(type()); } if(a.size()==1&&a.get(0).equals(primitive("v"))) a.clear(); if(a.contains(primitive("v"))) throw new IllegalArgumentException("void argument"); variadic=v; return List.copyOf(a); }
    }
    private static String decodeTemplate(String name) {
        int start=name.indexOf('<'); if(start<0 || !name.endsWith(">")) return name;
        String body=name.substring(start+1,name.length()-1); List<String> parts=new ArrayList<>();
        int depth=0, begin=0;
        for(int i=0;i<=body.length();i++) {
            if(i==body.length() || (body.charAt(i)==',' && depth==0)) {
                String a=body.substring(begin,i); try { Parser p=new Parser(a); T t=p.type(); if(p.peek()=='\0') a=render(t); } catch(RuntimeException ignored) {} parts.add(a); begin=i+1;
            } else if(body.charAt(i)=='<') depth++; else if(body.charAt(i)=='>') depth--;
        }
        return name.substring(0,start)+"<"+String.join(", ",parts)+">";
    }
    private static String render(T t) {
        return switch(t.kind) {
            case 'n' -> String.join("::",t.path);
            case 'P' -> render(t.child)+"*"; case 'R' -> render(t.child)+"&";
            case 'C' -> render(t.child)+" const"; case 'V' -> render(t.child)+" volatile";
            case 'p' -> switch(t.code) { case "c" -> "char"; case "Uc" -> "unsigned char"; case "Sc" -> "signed char"; case "i","Si" -> "int"; case "Ui" -> "unsigned int"; case "l","Sl" -> "long"; case "Ul" -> "unsigned long"; case "s","Ss" -> "short"; case "Us" -> "unsigned short"; case "b" -> "bool"; case "f" -> "float"; case "d" -> "double"; case "v" -> "void"; default -> t.code; }; default -> t.toString();
        };
    }
    private Sig parse(String original) {
        String clean=original.startsWith(".")?original.substring(1):original;
        for(String s:List.of(clean,clean.startsWith("_")?clean.substring(1):clean)) {
            for(int j=s.length()-2;j>0;j--) {
                if(!s.startsWith("__",j)) continue;
                try {
                    String name=decodeTemplate(s.substring(0,j)); Parser p=new Parser(s.substring(j+2));
                    List<String> scope=List.of(); if(Character.isDigit(p.peek())||p.peek()=='Q') scope=p.path();
                    String q=""; while(p.peek()=='C'||p.peek()=='V') q+=p.take();
                    if(p.take()!='F') continue;
                    List<T> a=p.args(); boolean var=p.variadic; T ret=null;
                    if(p.peek()=='_') { p.take(); ret=p.type(); }
                    if(p.peek()!='\0') continue;
                    boolean member=!q.isEmpty();
                    if((name.equals("__ct")||name.equals("__dt"))&&!scope.isEmpty()) { name=(name.equals("__dt")?"~":"")+classBase(scope.get(scope.size()-1)); member=true; ret=new T('P',null,List.of(),new T('n',null,scope,null,0,List.of(),false),0,List.of(),false); }
                    else if(name.startsWith("__op")) { Parser conv=new Parser(name.substring(4)); ret=conv.type(); if(conv.peek()!='\0') continue; name="operator "+describe(ret); member=true; }
                    else if(name.startsWith("__")&&OPS.containsKey(name.substring(2).split("<",2)[0])) name="operator "+OPS.get(name.substring(2).split("<",2)[0])+(name.contains("<")?name.substring(name.indexOf('<')):"");
                    return new Sig(name,scope,q,a,ret,var,member);
                } catch(RuntimeException ignored) { }
            }
        }
        return null;
    }
    // Keep C++ template punctuation; only remove whitespace and embedded
    // namespace separators (a scope component must remain a single name).
    private static String safe(String s) {
        return s.replace("::", ".").replaceAll("\\s+", "");
    }
    private static String classBase(String s) {
        int i=s.indexOf('<');
        return i<0?s:s.substring(0,i);
    }
    private static String original(Function f) {
        String c=f.getComment(); if(c!=null) for(String line:c.split("\\R")) if(line.startsWith("CodeWarrior: ")) return line.substring(13).trim();
        return f.getName();
    }
    private String describe(T t) {
        if(t==null) return "<unknown return>";
        return switch(t.kind) {
            case 'n' -> String.join("::",t.path);
            case 'P' -> describe(t.child)+"*";
            case 'R' -> describe(t.child)+"&";
            case 'C' -> describe(t.child)+" const";
            case 'V' -> describe(t.child)+" volatile";
            case 'A' -> describe(t.child)+"["+t.count+"]";
            case 'F' -> describe(t.child)+" ("+arguments(t.args,t.varargs)+")";
            default -> primitiveType(t.code).getName();
        };
    }
    private String arguments(List<T> a,boolean var) { List<String> names=new ArrayList<>(); for(T t:a) names.add(describe(t)); if(var) names.add("..."); return String.join(", ",names); }
    private DataType primitiveType(String k) {
        return switch(k) {
            case "v" -> VoidDataType.dataType; case "b" -> BooleanDataType.dataType;
            case "c" -> CharDataType.dataType; case "Sc" -> SignedCharDataType.dataType; case "Uc" -> UnsignedCharDataType.dataType;
            case "s","Ss" -> ShortDataType.dataType; case "Us" -> UnsignedShortDataType.dataType;
            case "i","Si" -> IntegerDataType.dataType; case "Ui" -> UnsignedIntegerDataType.dataType;
            case "l","Sl" -> LongDataType.dataType; case "Ul" -> UnsignedLongDataType.dataType;
            case "x","Sx" -> LongLongDataType.dataType; case "Ux" -> UnsignedLongLongDataType.dataType;
            case "f" -> FloatDataType.dataType; case "d" -> DoubleDataType.dataType; case "r" -> LongDoubleDataType.dataType;
            case "w" -> WideCharDataType.dataType; default -> throw new IllegalArgumentException(k);
        };
    }
    private void collect(T t) { if(t==null)return; if(t.kind=='n') classes.add(t.path); collect(t.child); for(T a:t.args) collect(a); }
    private Namespace namespace(List<String> path) throws Exception {
        Namespace parent=currentProgram.getGlobalNamespace();
        for(int i=0;i<path.size();i++) { String name=safe(path.get(i)); Namespace n=st.getNamespace(name,parent); if(n==null) { n=classes.contains(path.subList(0,i+1))?st.createClass(parent,name,SourceType.USER_DEFINED):st.createNameSpace(parent,name,SourceType.USER_DEFINED); println("Scope: "+n.getName(true)); } parent=n; }
        return parent;
    }
    private final Map<List<String>, DataType> resolvedTypes = new HashMap<>();
    private final Map<String, List<DataType>> typeIndex = new HashMap<>();
    private static String typeKey(String name) { return safe(name); }
    private void indexTypes(DataTypeManager manager) {
        Iterator<DataType> it=manager.getAllDataTypes();
        while(it.hasNext()) {
            DataType d=it.next();
            if(d instanceof Pointer || d instanceof Array || d instanceof FunctionDefinition) continue;
            typeIndex.computeIfAbsent(typeKey(d.getName()), k->new ArrayList<>()).add(d);
        }
    }
    private boolean generatedPlaceholder(DataType d) {
        return d instanceof Structure stype && provisional(stype) &&
            (d.getCategoryPath().getPath().equals("/CodeWarrior") ||
             d.getCategoryPath().getPath().startsWith("/CodeWarrior/"));
    }
    private List<DataType> matches(List<String> path, boolean local, boolean placeholders) {
        String leaf=typeKey(path.get(path.size()-1));
        String qualified=typeKey(String.join("::",path));
        Set<DataType> found=new LinkedHashSet<>();
        for(String key:new LinkedHashSet<>(List.of(leaf,qualified))) {
            for(DataType d:typeIndex.getOrDefault(key,List.of())) {
                if((d.getDataTypeManager()==dtm)!=local || generatedPlaceholder(d)!=placeholders) continue;
                if(path.size()>1 && !typeKey(d.getName()).equals(qualified)) {
                    String scope="/"+String.join("/",path.subList(0,path.size()-1).stream().map(CodeWarriorDemangle::typeKey).toList());
                    String category=typeKey(d.getCategoryPath().getPath());
                    if(!category.endsWith(scope)) continue;
                }
                found.add(d);
            }
        }
        return new ArrayList<>(found);
    }
    private DataType uniqueMatch(List<DataType> candidates, List<String> path) {
        if(candidates.isEmpty()) return null;
        DataType first=candidates.get(0);
        for(DataType d:candidates) {
            if(!first.isEquivalent(d)) {
                throw new IllegalArgumentException("Ambiguous datatype "+String.join("::",path)+": "+
                    candidates.stream().map(x->x.getDataTypeManager().getName()+":"+x.getPathName()).toList());
            }
        }
        return first;
    }
    private DataType named(List<String> path) {
        DataType cached=resolvedTypes.get(path); if(cached!=null) return cached;
        DataType d=uniqueMatch(matches(path,true,false),path);
        if(d==null) d=uniqueMatch(matches(path,false,false),path);
        if(d!=null) {
            if(d.getDataTypeManager()!=dtm) {
                println("Importing datatype: "+d.getDataTypeManager().getName()+":"+d.getPathName());
                d=dtm.resolve(d,DataTypeConflictHandler.DEFAULT_HANDLER);
            }
        } else {
            d=uniqueMatch(matches(path,true,true),path);
            if(d==null) {
                StringBuilder cat=new StringBuilder("/CodeWarrior");
                for(int i=0;i<path.size()-1;i++) cat.append('/').append(safe(path.get(i)));
                CategoryPath cp=new CategoryPath(cat.toString()); String name=safe(path.get(path.size()-1));
                d=dtm.getDataType(cp,name);
                if(d==null) d=dtm.addDataType(new StructureDataType(cp,name,0,dtm),DataTypeConflictHandler.KEEP_HANDLER);
            }
        }
        resolvedTypes.put(List.copyOf(path),d);
        return d;
    }
    private DataType datatype(T t) {
        return switch(t.kind) {
            case 'n' -> named(t.path);
            case 'P','R' -> new PointerDataType(datatype(t.child),dtm);
            case 'C','V' -> datatype(t.child);
            case 'A' -> { DataType d=datatype(t.child); if(d.isNotYetDefined()||d.getLength()<=0) throw new IllegalArgumentException("unknown array element layout"); yield new ArrayDataType(d,t.count,d.getLength(),dtm); }
            case 'F' -> { String name="fn_"+Integer.toUnsignedString(t.hashCode(),16); FunctionDefinitionDataType d=new FunctionDefinitionDataType(new CategoryPath("/CodeWarrior/FunctionTypes"),name,dtm); d.setReturnType(datatype(t.child)); ParameterDefinition[] a=new ParameterDefinition[t.args.size()]; for(int i=0;i<a.length;i++)a[i]=new ParameterDefinitionImpl(null,datatype(t.args.get(i)),null); d.setArguments(a); d.setVarArgs(t.varargs); yield dtm.addDataType(d,DataTypeConflictHandler.DEFAULT_HANDLER); }
            default -> primitiveType(t.code).clone(dtm);
        };
    }
    // Collect live-in register evidence before changing any signatures.
    private final Map<List<String>, Set<Integer>> aggregateEvidence = new HashMap<>();
    private final Set<List<String>> uncertainAggregates = new HashSet<>();
    private boolean provisional(Structure stype) {
        String desc=stype.getDescription();
        return stype.isNotYetDefined() || (desc!=null && desc.startsWith("Provisional size inferred") && stype.getNumDefinedComponents()==0);
    }
    private int gpr(Varnode v) {
        if(v==null || !v.isRegister()) return -1;
        for(int n=3;n<=10;n++) {
            var r=currentProgram.getRegister("r"+n);
            if(r!=null && v.getAddress().getAddressSpace().equals(r.getAddress().getAddressSpace()) &&
                v.getOffset()>=r.getAddress().getOffset() &&
                v.getOffset()+v.getSize()<=r.getAddress().getOffset()+r.getMinimumByteSize()) return n;
        }
        return -1;
    }
    private int integerWords(T t) {
        if(t.kind=='C'||t.kind=='V') return integerWords(t.child);
        if(t.kind=='P'||t.kind=='R'||t.kind=='A') return 1;
        if(t.kind!='p' || Set.of("f","d","r","v","x","Ux","Sx").contains(t.code)) return -1;
        int size=datatype(t).getLength(); return size>0 && size<=4 ? 1 : -1;
    }
    // CodeWarrior does not distinguish static and non-const instance methods
    // in all mangled names. Prefer existing ABI evidence, then the established
    // class naming convention; never infer membership from std alone.
    private boolean instanceMethod(Function f, Sig s) {
        if(s.scope.isEmpty()) return false;
        if(s.member || "__thiscall".equals(f.getCallingConventionName())) return true;
        for(Parameter p:f.getParameters())
            if(p.isAutoParameter() && "this".equals(p.getName())) return true;
        String owner=s.scope.get(s.scope.size()-1);
        if(classes.contains(s.scope) && owner.matches("[TCS][A-Z].*")) return true;
        Parameter[] old=f.getParameters();
        return classes.contains(s.scope) && old.length>s.args.size() && old.length>0 && old[0].getDataType() instanceof Pointer;
    }
    private void recoverAggregates(List<Work> work) throws Exception {
        aggregateEvidence.clear(); uncertainAggregates.clear();
        DecompInterface dec=new DecompInterface();
        try {
            if(!dec.openProgram(currentProgram)) { println("Aggregate analysis: decompiler unavailable"); return; }
            for(Work w:work) {
                monitor.checkCancelled(); Sig s=w.sig; Function f=w.f;
                if(s.varargs || (s.ret!=null && s.ret.kind=='n')) continue;
                T candidate=null; int known=0; boolean supported=true;
                for(T t:s.args) {
                    if(t.kind=='n' && datatype(t) instanceof Structure stype && provisional(stype)) {
                        if(candidate!=null) { supported=false; break; } candidate=t;
                    } else { int words=integerWords(t); if(words<0) { supported=false; break; } known+=words; }
                }
                if(!supported || candidate==null) continue;
                boolean member=instanceMethod(f,s);
                if(!member && classes.contains(s.scope)) continue; // ambiguous static/member
                boolean[] used=new boolean[11];
                // High p-code input varnodes include undeclared live-in registers (in_rN).
                DecompileResults result=dec.decompileFunction(f,30,monitor);
                if(!result.decompileCompleted() || result.getHighFunction()==null) continue;
                Iterator<PcodeOpAST> ops=result.getHighFunction().getPcodeOps();
                while(ops.hasNext()) {
                    PcodeOpAST op=ops.next();
                    for(int i=0;i<op.getNumInputs();i++) {
                        Varnode v=op.getInput(i); int n=gpr(v);
                        if(n>=3 && v.isInput()) used[n]=true;
                    }
                }
                int last=2; for(int n=3;n<=10;n++) if(used[n]) last=n;
                // Do not infer a size from a register-window boundary or holes.
                boolean contiguous=last>=3 && last<10;
                for(int n=3;n<=last;n++) if(!used[n]) contiguous=false;
                int bytes=(last-2-(member?1:0)-known)*4;
                if(!contiguous || bytes<8 || bytes>28) continue;
                aggregateEvidence.computeIfAbsent(candidate.path,k->new HashSet<>()).add(bytes);
                println("Aggregate live-in evidence: "+describe(candidate)+" = "+bytes+" bytes at "+f.getEntryPoint()+" (r3-r"+last+")");
            }
        } finally { dec.dispose(); }
        for(var entry:aggregateEvidence.entrySet()) {
            if(entry.getValue().size()!=1) { uncertainAggregates.add(entry.getKey()); println("Conflicting aggregate evidence: "+entry.getKey()+" "+entry.getValue()); continue; }
            int bytes=entry.getValue().iterator().next();
            DataType d=named(entry.getKey());
            if(d instanceof Structure stype && provisional(stype)) {
                if(!stype.isNotYetDefined() && stype.getLength()>bytes) { uncertainAggregates.add(entry.getKey()); println("Existing provisional aggregate larger than evidence; not shrinking: "+d.getPathName()); continue; }
                int current=stype.isNotYetDefined()?0:stype.getLength();
                if(bytes>current) stype.growStructure(bytes-current);
                stype.setDescription("Provisional size inferred from contiguous PPC live-in registers; layout and exact size unverified");
                println("Provisional aggregate: "+d.getPathName()+" = "+stype.getLength());
            }
        }
    }
    // Prove identity through value-preserving SSA operations only.
    private boolean isSelfValue(Varnode v, Varnode self, Set<Varnode> active) {
        if(v==null || v.getSize()!=self.getSize()) return false;
        if(v.equals(self)) return true;
        if(!active.add(v)) return false;
        try {
            PcodeOp op=v.getDef();
            if(op==null) return false;
            switch(op.getOpcode()) {
                case PcodeOp.COPY: case PcodeOp.CAST:
                    return isSelfValue(op.getInput(0),self,active);
                case PcodeOp.MULTIEQUAL:
                    if(op.getNumInputs()==0) return false;
                    for(int i=0;i<op.getNumInputs();i++)
                        if(!isSelfValue(op.getInput(i),self,active)) return false;
                    return true;
                default: return false;
            }
        } finally { active.remove(v); }
    }
    private void recoverSelfReturns(List<Work> work) throws Exception {
        DecompInterface dec=new DecompInterface();
        try {
            if(!dec.openProgram(currentProgram)) return;
            for(Work w:work) {
                monitor.checkCancelled();
                Function f=w.f;
                if(w.sig.ret!=null || !"__thiscall".equals(f.getCallingConventionName())) continue;
                Parameter self=null;
                for(Parameter p:f.getParameters())
                    if(p.isAutoParameter() && "this".equals(p.getName())) self=p;
                if(self==null || !(self.getDataType() instanceof Pointer)) continue;
                // Do not reinterpret void functions or explicit user-defined returns.
                if(f.getReturnType() instanceof VoidDataType || f.getSignatureSource()==SourceType.USER_DEFINED) continue;
                try {
                    dec.flushCache();
                    DecompileResults result=dec.decompileFunction(f,30,monitor);
                    if(!result.decompileCompleted() || result.getHighFunction()==null) continue;
                    HighFunction high=result.getHighFunction();
                    Varnode input=null;
                    Iterator<PcodeOpAST> ops=high.getPcodeOps();
                    List<Varnode> returns=new ArrayList<>();
                    Varnode[] storage=self.getVariableStorage().getVarnodes();
                    if(storage.length!=1) continue;
                    boolean valid=true;
                    while(ops.hasNext()) {
                        PcodeOp op=ops.next();
                        for(int i=0;i<op.getNumInputs();i++) {
                            Varnode v=op.getInput(i);
                            if(v.isInput() && v.getAddress().equals(storage[0].getAddress()) && v.getSize()==storage[0].getSize()) input=v;
                        }
                        if(op.getOpcode()==PcodeOp.RETURN) {
                            if(op.getNumInputs()!=2) { valid=false; break; }
                            returns.add(op.getInput(1));
                        }
                    }
                    if(!valid || input==null || returns.isEmpty()) continue;
                    for(Varnode v:returns) if(!isSelfValue(v,input,new HashSet<>())) { valid=false; break; }
                    if(!valid) continue;
                    f.setReturnType(self.getDataType(),SRC);
                    if(f.getReturnType().isEquivalent(self.getDataType()))
                        println("Verified self-return at "+f.getEntryPoint()+": "+f.getReturnType().getName());
                    else println("Self-return type readback mismatch at "+f.getEntryPoint());
                } catch(Exception e) { monitor.checkCancelled(); println("Self-return recovery failed at "+f.getEntryPoint()+": "+e); }
            }
        } finally { dec.dispose(); }
    }
    @Override public void run() throws Exception {
        println("V4.12: modifying program (GDT datatype reuse) "+currentProgram.getName());
        dtm=currentProgram.getDataTypeManager(); st=currentProgram.getSymbolTable(); classes.clear(); resolvedTypes.clear(); typeIndex.clear();
        indexTypes(dtm);
        DataTypeManagerService service=state.getTool()==null?null:state.getTool().getService(DataTypeManagerService.class);
        if(service!=null) {
            for(DataTypeManager manager:service.getDataTypeManagers()) if(manager!=dtm) indexTypes(manager);
        } else println("Datatype archive service unavailable; searching program types only");
        List<Work> work=new ArrayList<>();
        for(Function f:currentProgram.getFunctionManager().getFunctions(true)) { monitor.checkCancelled(); if(f.isThunk())continue; String raw=original(f); Sig s=parse(raw); if(s==null)continue; work.add(new Work(f,raw,s)); if(!s.scope.isEmpty() && (s.member || !s.scope.get(s.scope.size()-1).equals("std") && s.scope.get(s.scope.size()-1).matches("[TCS][A-Z].*")))classes.add(s.scope); for(T a:s.args)collect(a); collect(s.ret); }
        int ok=0,fail=0,partial=0;
        
        
        for(List<String> path:classes) { monitor.checkCancelled(); try { DataType d=named(path); if(dtm.getDataType(d.getCategoryPath(),d.getName())==null) throw new IllegalStateException("Type missing: "+d.getPathName()); println("Verified type: "+d.getPathName()); } catch(IllegalArgumentException e) { println(e.getMessage()); } }
        try { recoverAggregates(work); } catch(ghidra.util.exception.CancelledException e) { throw e; } catch(Exception e) { println("Aggregate analysis incomplete; continuing with existing types: "+e); }
        for(Work w:work) {
            monitor.checkCancelled(); Function f=w.f; Sig s=w.sig; boolean commit=false;
            try {
                Namespace ns=namespace(s.scope); if(classes.contains(s.scope))named(s.scope);
                f.setParentNamespace(ns); f.setName(safe(s.name),SourceType.USER_DEFINED);
                Function actual=currentProgram.getFunctionManager().getFunctionAt(f.getEntryPoint());
                if(actual==null || !actual.getName().equals(safe(s.name)) || !actual.getParentNamespace().equals(ns)) throw new IllegalStateException("Rename readback failed at "+f.getEntryPoint());
                println("Verified rename at "+f.getEntryPoint()+": "+w.original+" -> "+actual.getName(true));
                String full=(s.scope.isEmpty()?"":String.join("::",s.scope)+"::")+s.name;
                String note="CodeWarrior: "+w.original+"\n"+describe(s.ret)+" "+full+"("+arguments(s.args,s.varargs)+")"+(s.quals.contains("C")?" const":"")+(s.quals.contains("V")?" volatile":"");
                String old=f.getComment(); if(old==null||!old.contains(note))f.setComment(old==null||old.isEmpty()?note:old+"\n\n"+note);
                commit=true;
            } catch(Exception e) { println(w.original+": "+e); fail++; } 
            if(!commit)continue;
            
            commit=false;
            try {
                if(s.ret!=null && s.ret.kind!='n') { DataType d=datatype(s.ret); if(d.isNotYetDefined())throw new IllegalArgumentException("unknown return layout"); f.setReturnType(d,SRC); }
            } catch(Exception e) { println(w.original+" (return recovery failed): "+e); }
            try {
                List<Parameter> params=new ArrayList<>();
                Parameter[] oldParams=f.getParameters();
                // Named by-value class returns may use a caller-provided result buffer.
                // Restrict the explicit fallback to template classes with unknown layout.
                boolean resultBuffer=s.ret!=null && s.ret.kind=='n' &&
                    s.ret.path.get(s.ret.path.size()-1).contains("<") && datatype(s.ret).isNotYetDefined();
                boolean autoThis=false; for(Parameter p:oldParams) if(p.isAutoParameter()&&p.getName().equals("this")) autoThis=true;
                boolean member=instanceMethod(f,s);
                int oldIndex=0;
                if(resultBuffer && member) throw new IllegalArgumentException("member aggregate return: hidden parameter ordering requires verification");
                if(resultBuffer) {
                    params.add(new ParameterImpl("__return_storage_ptr",new PointerDataType(datatype(s.ret),dtm),currentProgram));
                    // Existing V4.5 signatures may have omitted the buffer entirely.
                    if(oldParams.length>0 && (oldParams[0].getName().equals("__return_storage_ptr") || oldParams.length>s.args.size())) oldIndex=1;
                }
                if(member&&!s.scope.isEmpty()) {
                    // The calling convention supplies the implicit object parameter.
                    if(oldParams.length>0 && (autoThis || oldParams.length>s.args.size())) oldIndex=1;
                }
                boolean unresolved=false;
                for(T a:s.args) {
                    DataType d=a.kind=='A'?new PointerDataType(datatype(a.child),dtm):datatype(a);
                    if(d.isNotYetDefined()||d.getLength()<=0 || (a.kind=='n' && uncertainAggregates.contains(a.path))) { unresolved=true; break; }
                    String n=oldIndex<oldParams.length && !oldParams[oldIndex].isAutoParameter() && oldParams[oldIndex].getSource()!=SourceType.DEFAULT ? oldParams[oldIndex].getName():null;
                    params.add(new ParameterImpl(n,d,currentProgram)); oldIndex+=Math.max(1,(d.getLength()+3)/4);
                }
                // CodeWarrior PPC destructor ABI: the deletion flag is not mangled.
                // Keep the decoded source argument list unchanged for the comment.
                if(member && s.name.startsWith("~") && s.args.isEmpty()) {
                    String n=oldIndex<oldParams.length && !oldParams[oldIndex].isAutoParameter() && oldParams[oldIndex].getSource()!=SourceType.DEFAULT ? oldParams[oldIndex].getName():null;
                    params.add(new ParameterImpl(n,ShortDataType.dataType.clone(dtm),currentProgram));
                }
                if(unresolved) {
                    // Do not overwrite the first explicit argument when membership is inferred.
                    throw new IllegalArgumentException("unresolved aggregate; existing storage retained");
                }

                if(member && !s.scope.isEmpty()) {
                    if(currentProgram.getCompilerSpec().getCallingConvention("__thiscall")==null) throw new IllegalArgumentException("compiler specification has no __thiscall; existing signature retained");
                    // Update convention and explicit parameters together; do not duplicate auto-this.
                    // Set the convention first, then replace explicit parameters only.
                    f.setCallingConvention("__thiscall");
                    f.replaceParameters(Function.FunctionUpdateType.DYNAMIC_STORAGE_FORMAL_PARAMS, true, SRC, params.toArray(new Parameter[0]));
                    boolean hasThis=false;
                    for(Parameter p:f.getParameters()) if(p.isAutoParameter() && p.getName().equals("this")) hasThis=true;
                    if(!hasThis) throw new IllegalStateException("__thiscall did not generate auto-this");
                } else {
                    if(resultBuffer) f.setReturnType(VoidDataType.dataType,SRC);
                    else if(s.ret!=null && s.ret.kind=='n') {
                        DataType result=datatype(s.ret);
                        if(result.isNotYetDefined()) throw new IllegalArgumentException("unknown named return layout; signature retained");
                        f.setReturnType(result,SRC);
                    }
                    f.replaceParameters(Function.FunctionUpdateType.DYNAMIC_STORAGE_FORMAL_PARAMS,true,SRC,params.toArray(new Parameter[0]));
                }
                f.setVarArgs(s.varargs);
                try {
                List<Parameter> actualParams = new ArrayList<>();
                for (Parameter p : f.getParameters()) if (!p.isAutoParameter()) actualParams.add(p);
                if (actualParams.size() != params.size()) throw new IllegalStateException("explicit parameter count mismatch: expected "+params.size()+", got "+actualParams.size());
                for (int k=0;k<params.size();k++) {
                    Parameter actualParam=actualParams.get(k);
                    if (!actualParam.getFormalDataType().isEquivalent(params.get(k).getFormalDataType())) throw new IllegalStateException("parameter type mismatch at explicit index "+k);
                    if (actualParam.getVariableStorage().isUnassignedStorage()) throw new IllegalStateException("unassigned storage at explicit index "+k);
                }
                if(member && s.name.startsWith("~") && s.args.isEmpty()) {
                    Parameter flag=actualParams.get(0);
                    var r4=currentProgram.getRegister("r4");
                    boolean inR4=false;
                    for(Varnode v:flag.getVariableStorage().getVarnodes()) {
                        if(r4!=null && v.isRegister() && v.getAddress().getAddressSpace().equals(r4.getAddress().getAddressSpace()) && v.getOffset()>=r4.getAddress().getOffset() && v.getOffset()+v.getSize()<=r4.getAddress().getOffset()+r4.getMinimumByteSize()) inR4=true;
                    }
                    if(!inR4) throw new IllegalStateException("destructor deletion flag not in r4: "+flag.getVariableStorage());
                    println("Verified destructor deletion flag at "+f.getEntryPoint()+": "+flag.getVariableStorage());
                }
                // Verify integer-only aggregate signatures occupy consecutive GPR slots.
                boolean checkGprs=!resultBuffer && !s.varargs && (s.ret==null || s.ret.kind!='n');
                boolean hasAggregate=false; int slot=member?4:3;
                for(T a:s.args) { if(a.kind=='n') hasAggregate=true; else if(integerWords(a)<0) checkGprs=false; }
                if(checkGprs && hasAggregate) {
                    for(int k=0;k<s.args.size();k++) {
                        Parameter p=actualParams.get(k); T a=s.args.get(k);
                        int words=a.kind=='n'?(datatype(a).getLength()+3)/4:integerWords(a);
                        if(slot+words-1>10) break; // stack boundary requires separate analysis
                        Set<Integer> regs=new HashSet<>();
                        for(Varnode v:p.getVariableStorage().getVarnodes()) {
                            for(int n=3;n<=10;n++) {
                                var r=currentProgram.getRegister("r"+n);
                                if(r!=null && v.isRegister() && v.getAddress().getAddressSpace().equals(r.getAddress().getAddressSpace()) && v.getOffset()<r.getAddress().getOffset()+r.getMinimumByteSize() && v.getOffset()+v.getSize()>r.getAddress().getOffset()) regs.add(n);
                            }
                        }
                        for(int n=slot;n<slot+words;n++) if(!regs.contains(n)) throw new IllegalStateException("aggregate ABI storage mismatch: expected r"+n+" for explicit parameter "+k+", got "+p.getVariableStorage());
                        slot+=words;
                    }
                }
                if(resultBuffer) {
                    Parameter first=actualParams.get(0);
                    if(first.getRegister()==null || !first.getRegister().getName().equals("r3")) throw new IllegalStateException("result buffer not allocated to r3");
                    println("Provisional explicit result buffer at "+f.getEntryPoint()+"; source return: "+describe(s.ret));
                }
                } catch(Exception verificationError) { println(w.original+" (signature applied; verification warning): "+verificationError); partial++; continue; }
                commit=true; ok++;
            } catch(Exception e) { println(w.original+" (signature skipped): "+e); partial++; }
        }
        recoverSelfReturns(work);
        int verified=0; for(Work w:work) { Function f=currentProgram.getFunctionManager().getFunctionAt(w.f.getEntryPoint()); if(f!=null && f.getName().equals(safe(w.sig.name)) && f.getParentNamespace().equals(namespace(w.sig.scope))) verified++; }
        println("Final database readback: "+verified+" / "+work.size()+" function names and scopes match");
        println("CodeWarrior: "+ok+" signatures applied, "+partial+" partial, "+fail+" failed; "+work.size()+" candidates");
    }
}
