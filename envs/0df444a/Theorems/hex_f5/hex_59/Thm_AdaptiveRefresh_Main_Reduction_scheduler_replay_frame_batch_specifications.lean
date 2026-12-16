-- Prove2me | Theorems.hex_f5.hex_59.Thm_AdaptiveRefresh_Main_Reduction_scheduler_replay_frame_batch_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_replay_frame_batch_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T14:31:45.812356+00:00
-- url     : https://prove2.me/theorems/f559df4d-9491-546d-a84b-30843dbe2cd8
-- title:
--   Correctness of the scheduler’s administrative and replay passes
-- statement:
--   The physical handlers preserve the live ledger and implement the normalized sequence of child edits.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
import Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_a6.hex_85.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseTimeline
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
import Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open private ledgerEraseRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch
open private retireHeadTest from Definitions.hex_e1.hex_e5.Def_AdaptiveRefresh_Main_Reduction_SchedulerCoordinatorLayout
open private contractedRow from Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
open private ledgerInsertRow from Definitions.hex_7c.hex_02.Def_AdaptiveRefresh_Main_Reduction_SchedulerReplayFrameBatch

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_replay_frame_batch_specifications :
  ((∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (fits : slot < 2^s.nr 2)
    (indexed : s.nm (ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0) = position+1)
    (inside : position < s.nm 0)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < t.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) ((if i = position then s.nm 0-1 else i)+1)))
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerEraseRow row slot index ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerEraseRow row slot index) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index position : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (present : (row slot index).isSome = true)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (ready : SchedulerEraseRow s position)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (count : t.nm 0 = s.nm 0-1)
    (lookup : ∀ i < t.nm 0, (readOutput t)[i]? = (readOutput s)[if i = position then s.nm 0-1 else i]?)
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let d := s.nr 41
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let last := s.nm (owner (s.nm 0))
      let next := s.nm (p+d)
      let prev := s.nm (p+d+d)
      let positions := Function.update (Function.update (Function.update s.nm (owner (position+1)) last)
        last (position+1)) p 0
      let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
      ∀ i, s.nr 56 ≤ i → t.nm i = writes i ∧ t.rm i = s.rm i),
    SchedulerLedgerContents t (ledgerEraseRow row slot index)
      (Function.update nodes slot ((nodes slot).erase (s.nr 44))))) ∧
  ((∀ (leading : List ArithmeticInstruction) (before after : List ℕ)
    (target : ℕ) (s : ArithmeticState) (hp : s.pc = leading.length) (hh : s.halted = false)
    (hSaved : s.nr 54 = target) (hBefore : ∀ t ∈ before, t < target),
    let p := leading ++ resumeDispatchCode leading.length (before ++ target :: after)
    let u := (arithmeticStep p)^[2 * before.length + 3] s
    u.pc = target ∧ u.halted = false ∧ u.nm = s.nm ∧ u.rm = s.rm ∧
      u.rr = s.rr ∧ ∀ r ≠ 55, u.nr r = s.nr r) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerSelectPiece pre.length ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let address := pieceContextAddress s.machine (s.machine.nr 27)
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+16 ∧ t.machine.halted = false ∧ t.machine.nr 4 = address ∧
      t.machine.nr 26 = s.machine.nm address ∧ t.machine.nr 1 = s.machine.nm address ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧ t.machine.nr 2 = s.machine.nr 2 ∧
      (∀ j, 8 < j → j ≠ 26 → j ≠ 27 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let link := s.machine.nr 45+s.machine.nr 41
    let first := s.machine.nm link
    let pc' := if first ≤ s.machine.nr 45 then pre.length+81 else pre.length+3
    let regs := Function.update (Function.update s.machine.nr 46 link) 44 first
    let t := (onlineStep P n m 0 T ε G false S ω)^[3] s
    t = {s with machine := {s.machine with pc := pc',nr := regs},work := s.work+3}) ∧
  (∀ (pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ schedulerContinueFrameCode dispatch ++ post
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := dispatch,nr := Function.update s.machine.nr 1 1},work := s.work+2}) ∧
  (∀ (P pre post : OnlineProgram) (before after : List ℕ) (target n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (resumeDispatchCode pre.length (before++target::after)).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (saved : s.machine.nr 54 = target) (smaller : ∀ address ∈ before, address < target),
    let ticks := 2*before.length+3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = target ∧ t.machine.halted = false ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j ≠ 55, t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (child : ArithmeticState)
    (layout : P = pre ++ (schedulerMountCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (stored : StoredChild regs s.machine child) (supported : RegistersSupported regs (activeChildState s.machine 0)),
    let ticks := 24+regs.length*(4*s.machine.nr 2+11)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+24+14*regs.length ∧ t.machine.halted = false ∧ activeChildState t.machine child.pc = child ∧
    (∀ j : Fin 9, t.machine.nr (childMetadataRegisters[j.val]'j.isLt) = s.machine.nm (metadataHead s.machine+j.val)) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62) ∧
  (∀ (P pre post : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T childPC : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (schedulerParkCode pre.length regs).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (supported : RegistersSupported regs (activeChildState s.machine childPC))
    (room : metadataHead s.machine+9 ≤ s.machine.nr 56),
    let ticks := regs.length*(4*s.machine.nr 2+11)+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+14*regs.length+24 ∧ t.machine.halted = false ∧
    StoredChild regs t.machine (activeChildState s.machine childPC) ∧
    (∀ j : Fin 9, t.machine.nm (metadataHead s.machine+j.val) = s.machine.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 56, i < metadataHead s.machine ∨ metadataHead s.machine+9 ≤ i →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    (∀ i, 0 < s.machine.nr 1 → (∀ k, i ≠ 8*k+5) →
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) 0 i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) 0 i) ∧
    (∀ i, 0 < s.machine.nr 1 →
      let a := ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i
      a < s.machine.nr 40 → t.machine.nm a = s.machine.nm a) ∧
    (∀ ctx < 2^s.machine.nr 2, ctx ≠ s.machine.nr 1 → 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre childDeletionCode post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} {message : EncodedUpdate}
    (input : ChildInputArrays s.machine cn cm η birth message)
    (separate : s.machine.nr 17+s.machine.nr 21 ≤ s.machine.nr 19) (room : s.machine.nr 19+2 ≤ s.machine.nr 56),
    let t := (onlineStep P n m 0 T ε G false S ω)^[6] s
    t = {s with machine := t.machine,work := s.work+6} ∧ t.machine.pc = pre.length+6 ∧ t.machine.halted = false ∧
    ChildInputArrays t.machine cn cm η birth ([1,s.machine.nr 15],[]) ∧
    t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ i, i < s.machine.nr 19 ∨ s.machine.nr 19+2 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ j, j ≠ 8 → j ≠ 9 → j ≠ 23 → j ≠ 24 → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s : InteractionState}
    (ready : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s),
    ∃ fuel, decodeEdits (fuel+1) (rows.drop (rows.length-frameRecordCount (edit::rest))) = some (edit::rest)) ∧
  (∀ (s : ArithmeticState) (childPC fuel i key : ℕ)
    (rows : Graph) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1)) (stride : s.nr 12 = 2*2^s.nr 2)
    (labels : s.nr 10 = parents.length) (count : s.nr 11 = edges.length)
    (room : s.nr 58+childInputCells parents.length edges.length ≤ s.nr 56),
    SchedulerBirthPayload s parents edges) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+122) (live : s.machine.halted = false) (running : s.done = false),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧
    t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length+98) (live : s.machine.halted = false) (running : s.done = false)
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 27))
    let ticks := 4*s.machine.nr 2+18+(if mark = 0 then 2 else 3)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 50 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 26 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e dims : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 2)
    (dimensions : (readOutput (activeChildState s.machine childPC))[i+1]? = some dims),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+28
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length+122 else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
    t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1) ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 12 = s.machine.nr 12 ∧ t.machine.nr 56 = s.machine.nr 56 ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (stride : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine childPC))[i]? = some e) (tag : e.id = 1),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let mark := s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) e.u)
    let ticks := (4*s.machine.nr 2+18+(if mark = 0 then 2 else 3))+18
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = (if 0 < mark ∧ mark < s.machine.nr 60 then pre.length else erase) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nr 60 = s.machine.nr 60-1 ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (selected : PieceBatch) (member : selected ∈ batches) (id : ℕ)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (resolved : nextRows = Function.update live.rows (live.slot selected.start.key)
      (fun i => (readOutput child.machine)[i]?.bind (contractedRow selected.checkpoint)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = live.slot k)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (delivered : child.G = (eraseFromPiece selected.checkpoint id).live)
    (stored : StoredChild regs (atContext t (live.slot selected.start.key)) child.machine)
    (otherStored : ∀ b ∈ batches, b.start.key ≠ selected.start.key →
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (live.slot selected.start.key))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, b.start.key ≠ selected.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.eraseEdge selected.start.key id)) t,
      updated.slot = live.slot ∧
      updated.paused = Function.update live.paused selected.start.key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers selected.start.key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (key : ℕ) (parents : List ℕ) (edges : Graph)
    (child : InteractionState) (buffer : ArithmeticState)
    (nextNodes : ℕ → List ℕ) (nextRows : ℕ → ℕ → Option Edge)
    (fresh : ∀ b ∈ batches, b.start.key ≠ key)
    (resolved : nextRows = Function.update live.rows (s.nr 59)
      (fun i => (readOutput child.machine)[i]?.bind (projectLedgerEdge parents)))
    (ledger : SchedulerLedgerContents t nextRows nextNodes)
    (directory : ∀ k, t.nm (pieceContextAddress t k) = Function.update live.slot key (s.nr 59) k)
    (next : t.nr 59 = s.nr 59+1) (room : t.nr 59 ≤ 2^t.nr 2) (positive : 2 ≤ s.nr 59)
    (delivered : child.G = edges)
    (stored : StoredChild regs (atContext t (s.nr 59)) child.machine)
    (otherStored : ∀ b ∈ batches,
      StoredChild regs (atContext t (live.slot b.start.key)) (live.paused b.start.key).machine)
    (metadata : ∀ j : Fin 9, t.nm (metadataHead (atContext t (s.nr 59))+j.val) =
      buffer.nr (childMetadataRegisters[j.val]'j.isLt))
    (otherMetadata : ∀ b ∈ batches, ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        (live.buffers b.start.key).nr (childMetadataRegisters[j.val]'j.isLt)),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.create key parents edges)) t,
      updated.slot = Function.update live.slot key (s.nr 59) ∧
      updated.paused = Function.update live.paused key child ∧
      updated.rows = nextRows ∧ updated.nodes = nextNodes ∧
      updated.buffers = fun k =>
        let previous := Function.update live.buffers key buffer k
        { previous with
          nm := t.nm
          rm := t.rm
          nr := Function.update previous.nr 56 (t.nr 56) }) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (P : OnlineProgram) (B : ResourceBounds)
    (C φ ε A : ℝ) (n m maxBirth : ℕ) (frame : Snapshot)
    (visible : frame.H = readOutput s) (valid : ValidGraph n frame.G)
    (decomp : ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint))
    (child : ∀ b ∈ batches, Nonempty (ChildCheckpoint P B maxBirth (ε*φ^5/(2*C^2)) b.checkpoint
      (readOutput (live.paused b.start.key).machine)))
    (uniformSize : ∀ labels cap, cap ≤ maxBirth → sizeBudget B labels cap (ε*φ^5/(2*C^2)) ≤ A*labels),
    Nonempty (DenseFrameAssembly C φ ε A n m frame)) ∧
  (∀ {regs : List (Bool × ℕ)} {batches : List PieceBatch} {s t : ArithmeticState}
    (live : SchedulerLiveLedger regs batches s) (removed : PieceBatch) (member : removed ∈ batches)
    (table : ∀ key, t.nm (pieceContextAddress t key) =
      if key = removed.start.key then 0 else live.slot key)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (next : t.nr 59 = s.nr 59)
    (images : ∀ ctx < 2^s.nr 2, 0 < ctx → ∀ i,
      contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
      contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i)
    (metadata : ∀ b ∈ batches, b.start.key ≠ removed.start.key → ∀ j : Fin 9,
      t.nm (metadataHead (atContext t (live.slot b.start.key))+j.val) =
        s.nm (metadataHead (atContext s (live.slot b.start.key))+j.val))
    (ledger : SchedulerLedgerContents t
      (Function.update live.rows (live.slot removed.start.key) (fun _ => none))
      (Function.update live.nodes (live.slot removed.start.key) [])),
    ∃ updated : SchedulerLiveLedger regs (advancePieceBatches batches (.remove removed.start.key)) t,
      updated.slot = Function.update live.slot removed.start.key 0 ∧
      updated.paused = live.paused ∧
      updated.rows = Function.update live.rows (live.slot removed.start.key) (fun _ => none) ∧
      updated.nodes = Function.update live.nodes (live.slot removed.start.key) [] ∧
      updated.buffers = fun k =>
        { live.buffers k with
          nm := t.nm
          rm := t.rm
          nr := Function.update (live.buffers k).nr 56 (t.nr 56) })) ∧
  ((∀ {s t : ArithmeticState}
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = s.nm) (real : t.rm = s.rm)
    (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s t : ArithmeticState} (key value : ℕ)
    (width : t.nr 2 = s.nr 2) (offset : t.nr 56 = s.nr 56) (allocation : t.nr 59 = s.nr 59)
    (metadata : t.nr 57 = s.nr 57) (logStride : t.nr 41 = s.nr 41) (tag : t.nr 63 = s.nr 63)
    (inputCursor : t.nr 58 = s.nr 58)
    (nat : t.nm = Function.update s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) value)
    (real : t.rm = s.rm) (calibration : SchedulerCalibrationFrame s t),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {s q t : ArithmeticState}
    (first : SchedulerAdministrativeFrame s q) (second : SchedulerAdministrativeFrame q t)
    (count : q.nm 0 ≤ s.nm 0),
    SchedulerAdministrativeFrame s t) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {batches : List PieceBatch} {key : ℕ} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs batches s)
    (next : SchedulerLiveLedger regs (advancePieceBatches batches (.remove key)) t)
    (slots : ∀ other, other ≠ key → next.slot other = old.slot other)
    (nodes : ∀ ctx, ctx ≠ old.slot key → next.nodes ctx = old.nodes ctx),
    old.retirementRows (.remove key::rest) =
      (if old.slot key = 0 then 0 else (old.nodes (old.slot key)).length) + next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s t : ArithmeticState}
    {before after : List PieceBatch} {edit : PieceEdit} {rest : List PieceEdit}
    (old : SchedulerLiveLedger regs before s) (next : SchedulerLiveLedger regs after t)
    (same : after = before) (slots : next.slot = old.slot) (nodes : next.nodes = old.nodes)
    (other : ∀ key, edit ≠ .remove key),
    old.retirementRows (edit::rest) = next.retirementRows rest) ∧
  (∀ {regs : List (Bool × ℕ)} {s : ArithmeticState}
    {bs cs : List PieceBatch} (same : bs = cs) (ledger : SchedulerLiveLedger regs bs s),
    let target : SchedulerLiveLedger regs cs s := same ▸ ledger
    target.paused = ledger.paused ∧ target.slot = ledger.slot ∧ target.nodes = ledger.nodes)) ∧
  ((∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes nextNodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (edge : Edge) (fits : slot < 2^s.nr 2) (fresh : row slot index = none)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [edge])
    (positions : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (owners : ∀ i < s.nm 0, t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)) =
      s.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (i+1)))
    (ownerNew : t.nm (ledgerOwnerAddress (s.nr 2) (s.nr 56) (s.nm 0+1)) =
      ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (cycles : ∀ ctx, 2 ≤ ctx → ctx < s.nr 59 →
      let head := ledgerRowAddress (s.nr 2) (s.nr 56) ctx 0 0
      (head::nextNodes ctx).Nodup ∧ LedgerCycle t.nm (8*2^s.nr 2) head (nextNodes ctx) ∧
      (∀ i, ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0 ∈ nextNodes ctx ↔
        (ledgerInsertRow row slot index edge ctx i).isSome = true) ∧
      (∀ addr ∈ nextNodes ctx, ∃ i, addr = ledgerRowAddress (s.nr 2) (s.nr 56) ctx (i+1) 0)),
    SchedulerLedgerContents t (ledgerInsertRow row slot index edge) nextNodes) ∧
  (∀ {s t : ArithmeticState} {row : ℕ → ℕ → Option Edge}
    {nodes : ℕ → List ℕ} (book : SchedulerLedgerContents s row nodes)
    (slot index : ℕ) (allocated : 2 ≤ slot ∧ slot < s.nr 59) (roomSlots : s.nr 59 ≤ 2^s.nr 2)
    (fresh : row slot index = none)
    (pointer : s.nr 44 = ledgerRowAddress (s.nr 2) (s.nr 56) slot (index+1) 0)
    (headAt : s.nr 45 = ledgerRowAddress (s.nr 2) (s.nr 56) slot 0 0)
    (stride : s.nr 41 = 8*2^s.nr 2)
    (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56) (nextSlot : t.nr 59 = s.nr 59)
    (output : readOutput t = readOutput s ++ [cachedRow s])
    (packed : LedgerPositions (LedgerNode (s.nr 2) (s.nr 56)) (ledgerOwnerAddress (s.nr 2) (s.nr 56)) t)
    (changes : let p := s.nr 44
      let h := s.nr 45
      let d := s.nr 41
      let neighbor := s.nm (h+d)
      let owner := ledgerOwnerAddress (s.nr 2) (s.nr 56)
      let indexed := Function.update (Function.update s.nm p (s.nm 0+1)) (owner (s.nm 0+1)) p
      let linked := Function.update (Function.update (Function.update (Function.update
        indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
      ∀ a, s.nr 56 ≤ a → t.nm a = linked a ∧ t.rm a = s.rm a),
    SchedulerLedgerContents t (ledgerInsertRow row slot index (cachedRow s))
      (Function.update nodes slot (s.nr 44::nodes slot)))) ∧
  ((∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ (eraseLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (ready : SchedulerEraseRow s.machine position),
    let ticks := 8*s.machine.nr 2+71
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let d := s.machine.nr 41
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length+77 ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (appendLedgerOutputCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (room : 3*(s.machine.nm 0+1) < s.machine.nr 56) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (node : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 44))
    (head : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 45))
    (next : LedgerNode (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm (s.machine.nr 45+s.machine.nr 41)))
    (fresh : s.machine.nm (s.machine.nr 44) = 0)
    (packed : LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56))
      (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) s.machine),
    let ticks := 4*s.machine.nr 2+47
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let p := s.machine.nr 44
    let h := s.machine.nr 45
    let d := s.machine.nr 41
    let neighbor := s.machine.nm (h+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let indexed := Function.update (Function.update s.machine.nm p (s.machine.nm 0+1)) (owner (s.machine.nm 0+1)) p
    let linked := Function.update (Function.update (Function.update (Function.update
      indexed (p+d) neighbor) (p+d+d) h) (h+d) p) (neighbor+d+d) p
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+50 ∧ t.machine.halted = false ∧
    readOutput t.machine = readOutput s.machine ++ [cachedRow s.machine] ∧
    (∀ a, 3*(s.machine.nm 0+1) < a → t.machine.nm a = linked a ∧ t.machine.rm a = s.machine.rm a) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) owner t.machine ∧
    (∀ j, j ∈ ([1,2,12,19,27,28,34,35,36,37,38,39,40,41,44,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (position : ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (above : s.machine.nr 45 < s.machine.nm (s.machine.nr 45+s.machine.nr 41))
    (ready : SchedulerEraseRow {s.machine with
      nr := Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41)) 44
        (s.machine.nm (s.machine.nr 45+s.machine.nr 41))} position),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    let d := s.machine.nr 41
    let p := s.machine.nm (s.machine.nr 45+d)
    let owner := ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)
    let tail := s.machine.nm (owner (s.machine.nm 0))
    let next := s.machine.nm (p+d)
    let prev := s.machine.nm (p+d+d)
    let positions := Function.update (Function.update (Function.update s.machine.nm (owner (position+1)) tail)
      tail (position+1)) p 0
    let writes := Function.update (Function.update positions (prev+d) next) (next+d+d) prev
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = pre.length ∧ t.machine.halted = false ∧
    t.machine.nm 0 = s.machine.nm 0-1 ∧
    (∀ i < t.machine.nm 0, (readOutput t.machine)[i]? = (readOutput s.machine)[if i = position then s.machine.nm 0-1 else i]?) ∧
    (∀ i, 3*s.machine.nm 0 < i → t.machine.nm i = writes i ∧ t.machine.rm i = s.machine.rm i) ∧
    LedgerPositions (LedgerNode (s.machine.nr 2) (s.machine.nr 56)) (ledgerOwnerAddress (s.machine.nr 2) (s.machine.nr 56)) t.machine ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nm (s.machine.nr 45+s.machine.nr 41) = s.machine.nr 45),
    let nr := Function.update (Function.update (Function.update s.machine.nr 46 (s.machine.nr 45+s.machine.nr 41))
      44 (s.machine.nr 45)) 1 1
    (onlineStep P n m 0 T ε G false S ω)^[5] s =
      {s with machine := {s.machine with pc := dispatch,nr := nr},work := s.work+5})) ∧
  ((∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (active : 0 < root) (fits : root < 2^bits) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.remove key::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.remove key::rest)),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+56,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
      (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
      t.machine.nm = (if lastRemovalRank key (.remove key::rest) = frameRecordCount (.remove key::rest) then
        Function.update s.machine.nm (frameRemovalAddress bits floor key) 0 else s.machine.nm) ∧
      t.machine.rm = s.machine.rm ∧ t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
      t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (marks : ∀ k, s.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k (.create key parents edges::rest))
    (later : PieceEdit.remove key ∈ rest),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 8*bits+62
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    SchedulerFrameCursor pre.length childPC bits root floor rows rest t ∧
    (∀ k, t.machine.nm (frameRemovalAddress bits floor k) = lastRemovalRank k rest) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 57 = s.machine.nr 57 ∧ t.machine.nr 59 = s.machine.nr 59 ∧
    t.machine.nr 41 = s.machine.nr 41 ∧ t.machine.nr 63 = s.machine.nr 63 ∧ t.machine.nr 58 = s.machine.nr 58) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key : ℕ)
    (parents : List ℕ) (edges : Graph) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.create key parents edges::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+48
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = birth ∧ t.machine.halted = false ∧
    SchedulerBirthPayload t.machine parents edges ∧ t.machine.nr 27 = key ∧
    t.machine.nr 60 = frameRecordCount rest ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    t.machine.nr 1 = root ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧
    t.machine.nr 12 = 2*2^bits ∧
    t.machine.nr 28 + (parents.length+edges.length)*(3*t.machine.nr 12) =
      physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    (∀ j, j ∈ ([38,40,41,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (key id : ℕ)
    (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (.eraseEdge key id::rest) s)
    (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    let ticks := 4*bits+38
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = erase ∧ t.machine.halted = false ∧
    t.machine.nr 27 = key ∧ t.machine.nr 15 = id ∧ t.machine.nr 60 = frameRecordCount rest ∧
    t.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount rest)+1) ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([1,2,12,38,41,56,57,58,59,61] : List ℕ) → t.machine.nr j = s.machine.nr j))) ∧
  ((∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot index : ℕ) (rest : List ℕ)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (first : nodes slot = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot (index+1) 0::rest)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 8*s.machine.nr 2+75
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length ∧ t.machine.halted = false ∧ t.machine.nm 0 = s.machine.nm 0-1 ∧
    SchedulerLedgerContents t.machine (ledgerEraseRow rows slot index) (Function.update nodes slot rest) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧
    (∀ j, j ∈ ([1,2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (layout : P = pre ++ schedulerRetireLoopCode pre.length dispatch ++ post)
    (slot : ℕ) (suffix : List ℕ) (s : InteractionState) (rows : ℕ → ℕ → Option Edge)
    (nodes : ℕ → List ℕ) (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (roomSlots : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (head : s.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0)
    (ring : nodes slot = suffix) (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := 5+suffix.length*(8*s.machine.nr 2+75)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    PackedLedgerFrame s.machine t.machine (s.machine.nm 0) ∧ t.machine.nm 0 ≤ s.machine.nm 0 ∧
    (∀ j, j ∈ ([2,12,27,28,34,35,36,37,38,39,40,41,45,51,52,56,57,58,59,60,61,63] : List ℕ) →
      t.machine.nr j = s.machine.nr j))) ∧
  ((∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (notRemoval : ∀ key, edit ≠ .remove key)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    ∃ ticks ≤ 4*bits+41,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameScan tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot ∧
        next.pieces.nodes = ready.pieces.nodes) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (retire replay childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (edits : List PieceEdit) (ranks : ℕ → ℕ) (pieces : List PieceBatch) (s : InteractionState)
    (decode : decodeEdits rows.length rows = some edits)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows ⟨0,ranks,pieces⟩ [] s),
    let P := pre ++ (schedulerFramePrepassCode pre.length retire replay).map .core ++ post
    let ticks := 8*bits+25
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    (∃ next : SchedulerPassInvariant regs replay childPC bits root floor rows ⟨frameRecordCount edits,ranks,pieces⟩ edits t,
      next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
    t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (pre post : OnlineProgram) (publish erase birth childPC bits root floor n m T : ℕ)
    (regs : List (Bool × ℕ)) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph)
    (tracker : FrameScanState) (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (ready : SchedulerPassInvariant regs pre.length childPC bits root floor rows tracker (edit::rest) s)
    (ranks : tracker.ranks = fun k => lastRemovalRank k (edit::rest))
    (skip : match edit with
      | .remove _ => True
      | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest)
    (active : 0 < root) (fits : root < 2^bits)
    (space : 3*s.machine.nm 0 < floor)
    (metadataBound : ∀ b ∈ tracker.batches, metadataHead (atContext s.machine (ready.pieces.slot b.start.key))+9 ≤ floor),
    let P := pre ++ (schedulerFrameReplayCode pre.length publish erase birth).map .core ++ post
    ∃ ticks ≤ 8*bits+62,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs pre.length childPC bits root floor rows (advanceFrameReplay tracker edit) rest t,
        next.pieces.paused = ready.pieces.paused ∧ next.pieces.slot = ready.pieces.slot) ∧
      (advanceFrameReplay tracker edit).ranks = (fun k => lastRemovalRank k rest) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine)) ∧
  ((∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 12*s.machine.nr 2+39
    let dir := pieceContextAddress s.machine (s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+48 ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nm dir ∧
    t.machine.nr 45 = ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nm dir) 0 0 ∧
    t.machine.nm = Function.update s.machine.nm dir 0 ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (dispatch n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (rows : ℕ → ℕ → Option Edge) (nodes : ℕ → List ℕ) (slot : ℕ)
    (layout : P = pre ++ schedulerRetireCode pre.length dispatch ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (book : SchedulerLedgerContents s.machine rows nodes)
    (lookup : s.machine.nm (pieceContextAddress s.machine (s.machine.nr 27)) = slot)
    (allocated : 2 ≤ slot ∧ slot < s.machine.nr 59) (fits : s.machine.nr 59 ≤ 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) (room : 3*s.machine.nm 0 < s.machine.nr 56),
    let ticks := (5+(nodes slot).length*(8*s.machine.nr 2+75))+(12*s.machine.nr 2+39)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = dispatch ∧ t.machine.halted = false ∧ t.machine.nr 1 = 1 ∧
    SchedulerLedgerContents t.machine (Function.update rows slot (fun _ => none)) (Function.update nodes slot []) ∧
    (∀ key, t.machine.nm (pieceContextAddress s.machine key) =
      (if key = s.machine.nr 27 then 0 else s.machine.nm (pieceContextAddress s.machine key))) ∧
    (∀ key, t.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key) =
      s.machine.nm (frameRemovalAddress (s.machine.nr 2) (s.machine.nr 56) key)) ∧
    (∀ j, j ∈ ([2,12,28,38,40,41,56,57,58,59,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ ctx < 2^s.machine.nr 2, 0 < ctx → ∀ i,
      contextBankView t.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) ctx i ∧
      contextBankView t.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i =
        contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) ctx i) ∧
    (∀ i, 3*s.machine.nm 0 < i → i < s.machine.nr 56 →
      t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i))) ∧
  (∀ (P scanPre scanPost retirePre retirePost : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (rows : Graph) (tracker : FrameScanState) (key : ℕ) (rest : List PieceEdit) (s : InteractionState)
    (scanLayout : P = scanPre ++ (schedulerFramePrepassCode scanPre.length retirePre.length replay).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (rootFits : 1 < 2^bits)
    (ready : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows tracker (.remove key::rest) s)
    (stride : s.machine.nr 41 = 8*2^bits) (space : 3*s.machine.nm 0 < floor)
    (metadataRoom : ∀ ctx < 2^bits, 3*s.machine.nm 0 < s.machine.nr 57+9*ctx ∧ s.machine.nr 57+9*ctx+9 ≤ floor),
    let ctx := ready.pieces.slot key
    let cost := 8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
    ∃ ticks ≤ cost,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      (∃ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan tracker (.remove key)) rest t,
        next.pieces.paused = ready.pieces.paused ∧
        (∀ other, other ≠ key → next.pieces.slot other = ready.pieces.slot other) ∧
        (∀ ctx, ctx ≠ ready.pieces.slot key → next.pieces.nodes ctx = ready.pieces.nodes ctx)) ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ SchedulerAdministrativeFrame s.machine t.machine) ∧
  (∀ (P scanPre scanPost replayPre replayPost retirePre retirePost : OnlineProgram)
    (publish erase birth childPC bits floor slots n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (rows : Graph) (edits : List PieceEdit)
    (batches : List PieceBatch) (s : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (scanLayout : P = scanPre ++
      (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).map .core ++ scanPost)
    (retireLayout : P = retirePre ++ schedulerRetireCode retirePre.length scanPre.length ++ retirePost)
    (replayLayout : P = replayPre ++ (schedulerFrameReplayCode replayPre.length publish erase birth).map .core ++ replayPost)
    (coordinator : ℕ) (scanAbove : coordinator ≤ scanPre.length)
    (retireAbove : coordinator ≤ retirePre.length) (replayAbove : coordinator ≤ replayPre.length)
    («protected» : List ℕ)
    (protection : BernsteinCoordinatorProtection «protected»
      scanPre.length (schedulerFramePrepassCode scanPre.length retirePre.length replayPre.length).length
      retirePre.length (schedulerRetireCode retirePre.length scanPre.length).length
      replayPre.length (schedulerFrameReplayCode replayPre.length publish erase birth).length)
    (rootFits : 1 < 2^bits) (decoded : decodeEdits rows.length rows = some edits)
    (initial : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows
      ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s)
    (scanExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (replayExtra : ∀ scan suffix q, (Fin (slots+1) → BucketTape) →
      SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan suffix q → Prop)
    (extraInitial : scanExtra ⟨frameRecordCount edits,fun _ => 0,batches⟩ edits s tapes initial)
    (replaySpace : ∀ scan edit rest q unread
      (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread ready → 3*q.machine.nm 0 < floor)
    (metadataSpace : ∀ scan edit rest q unread
      (state : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (edit::rest) q),
      replayExtra scan (edit::rest) q unread state →
      ∀ b ∈ scan.batches, metadataHead (atContext q.machine (state.pieces.slot b.start.key))+9 ≤ floor)
    (scanSpace : ∀ scan key rest q unread
      (state : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows scan (.remove key::rest) q),
      scanExtra scan (.remove key::rest) q unread state →
      let ctx := state.pieces.slot key
      q.machine.nr 41 = 8*2^bits ∧ 3*q.machine.nm 0 < floor ∧
      (∀ j < 2^bits, 3*q.machine.nm 0 < q.machine.nr 57+9*j ∧ q.machine.nr 57+9*j+9 ≤ floor))
    (extraScan : ∀ scan edit rest q unread ticks ready,
      scanExtra scan (edit::rest) q unread ready →
      ticks ≤ (match edit with
        | .remove key =>
          let ctx := ready.pieces.slot key
          8*bits+52+(if ctx = 0 then 0 else 12*bits+44+(ready.pieces.nodes ctx).length*(8*bits+75))
        | _ => 4*bits+41) →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs scanPre.length childPC bits 1 floor rows (advanceFrameScan scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      (∀ key, (match edit with | .remove other => key ≠ other | _ => True) →
        next.pieces.slot key = ready.pieces.slot key) →
      ready.pieces.retirementRows (edit::rest) = next.pieces.retirementRows rest +
        (match edit with
          | .remove key => if ready.pieces.slot key = 0 then 0 else (ready.pieces.nodes (ready.pieces.slot key)).length
          | _ => 0) →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      scanExtra (advanceFrameScan scan edit) rest t unread next)
    (extraRestart : ∀ ranks survivors q unread ready,
      scanExtra ⟨0,ranks,survivors⟩ [] q unread ready →
      let t := (onlineStep P n m 0 T ε G false S ω)^[8*bits+25] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows ⟨frameRecordCount edits,ranks,survivors⟩ edits t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+(8*bits+25) → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < 8*bits+25, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra ⟨frameRecordCount edits,ranks,survivors⟩ edits t unread next)
    (extraSkip : ∀ scan edit rest q unread ticks ready,
      replayExtra scan (edit::rest) q unread ready →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => True | .create key _ _ | .eraseEdge key _ => .remove key ∈ rest) →
      ticks ≤ 8*bits+62 →
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] q
      ∀ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows (advanceFrameReplay scan edit) rest t,
      t.history.2.2 = q.history.2.2 →
      t.work = q.work+ticks → SchedulerAdministrativeFrame q.machine t.machine → next.pieces.paused = ready.pieces.paused →
      next.pieces.slot = ready.pieces.slot →
      (∀ i < ticks, let pc := ((onlineStep P n m 0 T ε G false S ω)^[i] q).machine.pc
        coordinator ≤ pc ∧ pc ∉ «protected») →
      replayExtra (advanceFrameReplay scan edit) rest t unread next)
    (activate : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun q => popActivationTape (schedulerActiveSlot slots q))
      ∀ scan edit rest q unread ready,
      replayExtra scan (edit::rest) q unread ready →
      edit ∈ edits →
      scan.ranks = (fun key => lastRemovalRank key (edit::rest)) →
      (match edit with | .remove _ => False | .create key _ _ | .eraseEdge key _ => .remove key ∉ rest) →
      ∃ ticks, let t := routed^[ticks] (q,unread)
        ∃ next, replayExtra (advanceFrameReplay scan edit) rest t.1 t.2 next ∧ t.1.outputs = q.outputs ∧ t.1.G = q.G),
    let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun q => popActivationTape (schedulerActiveSlot slots q))
    ∃ ticks, let t := routed^[ticks] (s,tapes)
      ∃ next, replayExtra ⟨0,(fun _ => 0),edits.foldl advancePieceBatches batches⟩ [] t.1 t.2 next ∧
      t.1.outputs = s.outputs ∧ t.1.G = s.G) := by sorry

end AdaptiveRefresh.Main.Reduction
