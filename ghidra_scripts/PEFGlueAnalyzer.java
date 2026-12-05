// Recognize classic Mac PowerPC transition-vector pointer glue.
// @category PowerPC.PEF
import java.util.*;
import ghidra.app.script.GhidraScript;
import ghidra.program.database.SpecExtension;
import ghidra.program.model.address.*;
import ghidra.program.model.data.*;
import ghidra.program.model.listing.*;
import ghidra.program.model.mem.*;
import ghidra.program.model.symbol.SourceType;

public class PEFGlueAnalyzer extends GhidraScript {
    private static final String FIXUP = "mac_pef_ptr_glue_v1";
    private static final byte[] PATTERN = {
        (byte)0x80,0x0c,0,0,(byte)0x90,0x41,0,0x14,
        0x7c,0x09,0x03,(byte)0xa6,(byte)0x80,0x4c,0,4,
        0x4e,(byte)0x80,4,0x20
    };
    private static final String XML = """
        <callfixup name="mac_pef_ptr_glue_v1">
          <target name="__ptr_glue"/>
          <pcode><body><![CDATA[
            r0 = *:4 r12;
            *:4 (r1 + 0x14) = r2;
            CTR = r0;
            r2 = *:4 (r12 + 4);
            call [CTR];
          ]]></body></pcode>
        </callfixup>
        """;
    @Override public void run() throws Exception {
        if (currentProgram == null) return;
        if (!currentProgram.getLanguage().getProcessor().toString().equalsIgnoreCase("PowerPC") ||
            !currentProgram.getLanguage().isBigEndian() || currentProgram.getDefaultPointerSize() != 4) {
            printerr("Requires 32-bit big-endian PowerPC."); return;
        }
        Memory memory = currentProgram.getMemory();
        List<Address> matches = new ArrayList<>();
        for (MemoryBlock block : memory.getBlocks()) {
            if (!block.isExecute() || !block.isInitialized()) continue;
            Address cursor = block.getStart();
            while (cursor != null && cursor.compareTo(block.getEnd()) <= 0) {
                monitor.checkCancelled();
                Address hit = memory.findBytes(cursor, block.getEnd(), PATTERN, null, true, monitor);
                if (hit == null) break;
                if ((hit.getOffset() & 3) == 0) matches.add(hit);
                cursor = hit.next();
            }
        }
        if (matches.isEmpty()) { println("No exact pointer-glue pattern found; nothing changed."); return; }
        println("Found " + matches.size() + " exact glue candidate(s).");
        List<Function> functions = new ArrayList<>();
        for (Address hit : matches) {
            Function f = getFunctionAt(hit);
            if (f == null) { println("Skipping " + hit + ": no existing function at entry."); continue; }
            if (f.getCallFixup() != null && !FIXUP.equals(f.getCallFixup())) {
                println("Skipping " + hit + ": existing different call fixup."); continue;
            }
            functions.add(f);
        }
        if (functions.isEmpty()) return;
        // GhidraScript supplies the program transaction. Avoid nested transactions.
        SpecExtension extension = new SpecExtension(currentProgram);
        extension.addReplaceCompilerSpecExtension(XML, monitor);
        println("Compiler specification accepted the p-code fixup.");
        DataTypeManager dtm = currentProgram.getDataTypeManager();
        CategoryPath category = new CategoryPath("/MacPEF");
        if (dtm.getDataType(category, "TVector") == null) {
            StructureDataType tv = new StructureDataType(category, "TVector", 0, dtm);
            tv.add(new PointerDataType(null, 4, dtm), 4, "entry", "Executable entry address; signature varies by target");
            tv.add(new PointerDataType(null, 4, dtm), 4, "toc", "Destination TOC pointer");
            dtm.addDataType(tv, DataTypeConflictHandler.KEEP_HANDLER);
        }
        int count = 0;
        for (Function f : functions) {
            monitor.checkCancelled();
            f.setCallFixup(FIXUP);
            if (f.getSymbol().getSource() == SourceType.DEFAULT) {
                try { f.setName(count == 0 ? "__ptr_glue" : "__ptr_glue_" + f.getEntryPoint(), SourceType.ANALYSIS); }
                catch (Exception e) { println("Name preserved: " + e.getMessage()); }
            }
            if (!FIXUP.equals(f.getCallFixup())) throw new IllegalStateException("Fixup readback failed at " + f.getEntryPoint());
            println("Applied and verified fixup at " + f.getEntryPoint() + " (" + f.getName() + ")");
            count++;
        }
        println("Applied " + count + " fixup(s). Refresh decompiler and inspect callers, not just the glue body.");
    }
}
