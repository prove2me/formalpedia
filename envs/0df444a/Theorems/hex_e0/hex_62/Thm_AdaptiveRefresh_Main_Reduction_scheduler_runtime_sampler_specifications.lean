-- Prove2me | Theorems.hex_e0.hex_62.Thm_AdaptiveRefresh_Main_Reduction_scheduler_runtime_sampler_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_runtime_sampler_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-18T16:39:07.254951+00:00
-- url     : https://prove2.me/theorems/e062c29b-5e08-5b0f-8682-92f42e378496
-- title:
--   The installed sampler birth and erase callbacks meet their runtime certificates
-- statement:
--   A fresh birth and a delivered erase update the authorized sampler and its ledger entry, retaining the existing child observations and work bounds.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_95.hex_00.Def_AdaptiveRefresh_Main_Reduction_SchedulerRuntimeSampler

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing
open MeasureTheory
open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_runtime_sampler_specifications :
  (∀ (P : OnlineProgram) (slots entry decompCallback pieceCallback resume K n m T : ℕ)
    (ε confidence η : ℝ) (G : Graph) (S : Strategy) (full : Fin (slots+1) → BucketTape)
    (slot : Fin (slots+1)) (time : ℕ)
    (mounted : InteractionState) (parents : List ℕ) (edges : Graph)
    (reached : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (active : mounted ∈ schedulerLiveEntry slots entry slot)
    (first : ∀ i < time,
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1 ∉
        schedulerLiveEntry slots entry slot)
    (fresh : ∀ i < time,
      let q := ((bernsteinRoutedStep slots P n m T ε G S)^[i] (({G := G} : InteractionState),full)).1
      q ∈ schedulerDrawStates P → schedulerActiveSlot slots q ≠ slot)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T P ε confidence η G S slot),
    let bits := capacityBits (max 2 m)
    let native := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram native) (RAMImplementation.sampledTransferBounds native ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {P : OnlineProgram} {slots entry decompCallback pieceCallback resume K n m T : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {full : Fin (slots+1) → BucketTape}
    {slot : Fin (slots+1)} {time : ℕ} {mounted : InteractionState}
    {parents : List ℕ} {edges : Graph}
    (position : ((bernsteinRoutedStep slots P n m T ε G S)^[time] (({G := G} : InteractionState),full)).1 = mounted)
    (arrived : mounted ∈ schedulerLiveEntry slots entry slot)
    (prior : BernsteinUnusedSlot P slots entry n m T ε G S full slot time)
    (input : ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]))
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (success : ∀ u, full ∉ bernsteinChildBad slots entry decompCallback pieceCallback resume K n m T
      P ε confidence η G S u),
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots decompCallback pieceCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {P : OnlineProgram} {slots entry rootCallback childCallback resume K n m T time ticks : ℕ}
    {ε confidence η : ℝ} {G : Graph} {S : Strategy} {ω : BucketTape}
    {full unread : Fin (slots+1) → BucketTape} {s : InteractionState}
    {slot : Fin (slots+1)} {forbidden : List ℕ}
    {parents : List ℕ} {edges : Graph}
    (prior : BernsteinReplayReach P slots entry n m T ε G S full time s unread)
    (fresh : s.machine.nr 59 ≤ slot.val)
    (quiet : BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden)
    («protected» : entry ∈ forbidden)
    (history : ((onlineStep P n m 0 T ε G false S ω)^[ticks] s).history.2.2 = s.history.2.2)
    (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (good : ∀ u, full ∉ bernsteinChildBad slots entry rootCallback childCallback resume K
      n m T P ε confidence η G S u),
    let mounted := ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1
    mounted.machine.pc = entry → mounted.done = false → mounted.machine.halted = false →
    mounted.machine.nr 1 = slot.val → ChildInputArrays mounted.machine parents.length edges.length η edges ([],[]) →
    let bits := capacityBits (max 2 m)
    let strength := K*bits^2
    Successful (RAMImplementation.sampledRefreshProgram strength) (RAMImplementation.sampledTransferBounds strength ((bits : ℝ)*confidence))
      parents.length edges.length 0 edges.length η edges true
      (schedulerInducedStrategy slots rootCallback childCallback resume P n m T ε G S full slot)
      (fun live output => opNorm (laplacian parents.length output-laplacian parents.length live) ≤
        η*initialMaxDegree parents.length edges) (full slot)) ∧
  (∀ {callbackRate : ℕ} {Authorized : ℕ → Strategy → BucketTape → Prop}
    {Track : (ℕ → InteractionState) → ℕ → ℕ → InteractionState →
      (ℕ → ℕ) → (ℕ → InteractionState) → ArithmeticState → Prop}
    {P replayPre : OnlineProgram} {regs : List (Bool × ℕ)}
    {childPC bits floor slots limit n m T strength maxBirth key id : ℕ} {ε η : ℝ} {B : ResourceBounds}
    {G rows : Graph} {S : Strategy} {s : InteractionState}
    {unread : Fin (slots+1) → BucketTape} {scan : FrameScanState} {rest : List PieceEdit}
    {origin : ArithmeticState} {initial : Bool} {final : List PieceBatch}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (stillLive : .remove key ∉ rest)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (execute : ∀ b ∈ scan.batches, ∀ selected : b.start.key = key,
      (∃ e ∈ b.checkpoint.live, e.id = id) → ∀ fit : ready.pieces.slot b.start.key < slots+1,
      ∀ actual : BernsteinLiveSampler strength maxBirth B η b (ready.pieces.paused b.start.key),
      unread ⟨ready.pieces.slot b.start.key,fit⟩ = (fun i =>
        actual.tape ((ready.pieces.paused b.start.key).history.2.2.length+i)) →
      let original : PieceEdit := .eraseEdge b.start.key id
      Authorized (ready.pieces.slot b.start.key) actual.strategy actual.tape →
      ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan original) rest t.1,
        t.1.outputs = s.outputs ∧ t.1.G = s.G ∧ t.1.work = s.work+ticks ∧
        Nonempty (SchedulerSamplerCheckpoint strength η {b with erasedRev := id::b.erasedRev}
          actual.strategy actual.tape (next.pieces.paused b.start.key)) ∧
        next.pieces.slot = ready.pieces.slot ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
        (∀ other, other ≠ b.start.key → next.pieces.paused other = ready.pieces.paused other) ∧
        (next.pieces.paused b.start.key).outputs.length = (ready.pieces.paused b.start.key).outputs.length+1 ∧
        t.2 = Function.update unread ⟨ready.pieces.slot b.start.key,fit⟩
          (fun i => actual.tape ((next.pieces.paused b.start.key).history.2.2.length+i)) ∧
        SchedulerPrivateTransition s.machine t.1.machine (ready.pieces.slot b.start.key) ∧
        SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers b.start.key).nr 19)
          (ready.pieces.slot b.start.key) s.machine t.1.machine ∧
        BernsteinDeletionReceipt (ready.pieces.paused b.start.key) (next.pieces.paused b.start.key) callbackRate ticks ∧
        Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot b.start.key) ticks (next.pieces.paused b.start.key) next.pieces.slot next.pieces.paused (next.pieces.buffers b.start.key)),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
      ∃ next : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows
          (advanceFrameReplay scan (.eraseEdge key id)) rest t.1,
        BernsteinSamplerArchive strength maxBirth slots B η next.pieces t.2 (some Authorized) ∧
        BernsteinReplayMemory initial limit origin t.1.machine ∧ t.1.outputs = s.outputs ∧ t.1.G = s.G ∧
          t.1.work = s.work+ticks ∧ t.1.machine.nr 59 = s.machine.nr 59 ∧
          SchedulerPrivateArrays (3*(limit*maxBirth+1)) ((ready.pieces.buffers key).nr 19)
            (ready.pieces.slot key) s.machine t.1.machine ∧
          BernsteinDeletionReceipt (ready.pieces.paused key) (next.pieces.paused key) callbackRate ticks ∧
          Track (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1) (ready.pieces.slot key) ticks (next.pieces.paused key) next.pieces.slot next.pieces.paused (next.pieces.buffers key)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate erase childPC bits floor slots limit n m T strength maxBirth : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows edges : Graph) (parents : List ℕ)
    (S strategy : Strategy) (ω tape : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread authority)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (bounds : PositiveBounds B) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (authorized : match authority with
      | none => True
      | some valid => valid (s.machine.nr 59) strategy tape)
    (edgeCount : edges.length ≤ maxBirth)
    (validBirth : ValidGraph parents.length edges) (unitBirth : UnweightedInput edges)
    (unitTape : ∀ i, tape i ∈ Set.Ico (0 : ℝ) 1)
    (nativeRate : ℕ)
    (initialBudget : initBudget B parents.length edges.length η ≤ (nativeRate : ℝ)*(2+parents.length+edges.length))
    (stream : unread ⟨s.machine.nr 59,room.trans_le tapeRoom⟩ = tape)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58),
    bernsteinReplay_runBirthSpec (authority := authority) lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      callback gate erase childPC bits floor slots limit n m T strength maxBirth ε η B G rows edges parents
      S strategy ω tape s unread scan key rest final initial origin ready logical archive memory kept bounds ηnonneg
      tracked seed arrayRoom room tapeRoom rowFits authorized edgeCount validBirth unitBirth unitTape nativeRate
      initialBudget stream logBase logStride rootStride tolerance packed descriptorBase inputBase) ∧
  (∀ {Authorized : ℕ → Strategy → BucketTape → Prop}
    (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ))
    (callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ)
    (ε η : ℝ) (B : ResourceBounds) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape)
    (scan : FrameScanState) (key id : ℕ) (rest : List PieceEdit) (final : List PieceBatch)
    (initial : Bool) (origin : ArithmeticState)
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (archive : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (choose : BernsteinSamplerArchive strength maxBirth slots B η ready.pieces unread (some Authorized))
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits),
    bernsteinReplay_runEraseSpec (Authorized := Authorized) lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit
      ε η B G rows S ω s unread scan key id rest final initial origin ready logical archive memory choose
      unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride) ∧
  (∀ {first : Bool} {origin : ArithmeticState}
    (P replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) (gate erase entry childPC bits floor slots n m T limit : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (key : ℕ) (parents : List ℕ) (edges : Graph) (rest : List PieceEdit)
    (s : InteractionState) (unread : Fin (slots+1) → BucketTape) (forbidden : List ℕ)
    (layout : P = replayPre++(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).map .core++replayPost)
    (launch : P = birthPre++schedulerBirthLaunchCode birthPre.length entry regs++birthPost)
    (ready : SchedulerFrameCursor replayPre.length childPC bits 1 floor rows (.create key parents edges::rest) s)
    (running : s.done = false) (clear : s.machine.nm (frameRemovalAddress bits floor key) = 0)
    (space : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (memory : BernsteinReplayMemory first limit origin s.machine) (room : s.machine.nr 59 < limit)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (excludeHeader : ∀ pc ∈ forbidden, pc < replayPre.length ∨
      replayPre.length+(schedulerFrameReplayCode replayPre.length gate erase birthPre.length).length ≤ pc)
    (excludeLaunch : ∀ pc ∈ forbidden, pc < birthPre.length ∨
      birthPre.length+(schedulerBirthLaunchCode birthPre.length entry regs).length ≤ pc),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let headTicks := 4*bits+48
    let header := (step^[headTicks] (s,unread)).1
    let launchTicks := ((regs.length+1)*(4*bits+11)+4)+
      ((12*bits+45)+(7*parents.length+26*edges.length+43))
    RegistersSupported regs (activeChildState header.machine 0) → (true,2000) ∈ regs →
    let ticks := headTicks + launchTicks
    let mounted := (step^[ticks] (s,unread)).1
    BernsteinQuiet P slots n m T ε G S (s,unread) ticks forbidden ∧
      mounted.machine.pc = entry ∧ mounted.done = false ∧ mounted.machine.halted = false ∧
      mounted.machine.nr 1 = s.machine.nr 59 ∧ mounted.machine.nr 59 = s.machine.nr 59+1 ∧
      ChildInputArrays mounted.machine parents.length edges.length
        (header.machine.rm (header.machine.nr 57)) edges ([],[])) ∧
  (∀ (lead tail parkPre parkPost replayPre replayPost birthPre birthPost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback resume gate erase childPC bits floor slots limit n m T K maxBirth : ℕ}
    {ε η confidence : ℝ} {G rows edges : Graph} {parents : List ℕ} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState} {time : ℕ}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.create key parents edges::rest) s)
    (logical : BernsteinReplayEdits scan (.create key parents edges::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (kept : .remove key ∉ rest) (ηnonneg : 0 ≤ η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (seed : (true,2000) ∈ regs)
    (arrayRoom : s.machine.nr 58+childInputCells parents.length edges.length ≤ floor)
    (room : s.machine.nr 59 < limit) (tapeRoom : limit ≤ slots+1) (rowFits : maxBirth ≤ 2^bits)
    (edgeCount : edges.length ≤ maxBirth) (valid : ValidGraph parents.length edges) (unit : UnweightedInput edges)
    (nativeRate : ℕ)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits) (tolerance : s.machine.rm (s.machine.nr 57) = η)
    (packed : 3*(limit*maxBirth+1) < 8*2^bits)
    (descriptorBase : s.machine.nr 57 = 8*2^bits) (inputBase : 18*2^bits ≤ s.machine.nr 58),
    bernstein59BirthSpec lead tail parkPre parkPost replayPre replayPost birthPre birthPost regs
      (rootCallback := rootCallback) (callback := callback) (resume := resume) (gate := gate) (erase := erase)
      (childPC := childPC) (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m)
      (T := T) (K := K) (maxBirth := maxBirth) (ε := ε) (η := η) (confidence := confidence) (G := G)
      (rows := rows) (edges := edges) (parents := parents) (S := S) (ω := ω) (s := s) (full := full)
      (unread := unread) (scan := scan) (key := key) (rest := rest) (final := final) (initial := initial)
      (origin := origin) (time := time) ready logical memory kept ηnonneg tracked seed arrayRoom room tapeRoom
      rowFits edgeCount valid unit nativeRate logBase logStride rootStride tolerance packed descriptorBase inputBase) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {regs : List (Bool × ℕ)} {before after : List PieceBatch} {s : InteractionState}
    {prior : SchedulerLiveLedger regs before s.machine}
    (observed : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full s prior unread)
    (slot : Fin (slots+1)) (issued : slot.val = s.machine.nr 59)
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi slot.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback,resume])
    (outsideRoot : hi ≤ decomposition) (outsideSampler : hi ≤ callback)
    (rootBefore : decomposition < callback) (nativeBefore : hi ≤ resume) (returnBefore : endAt ≤ resume)
    (realCallback : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (nativeContext : ∀ i, mount ≤ i → i < visit.index →
      ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1.machine.nr 1 = slot.val)
    (next : SchedulerLiveLedger regs after
      ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine)
    (allocated : ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.nr 59 =
      s.machine.nr 59+1)
    (survivors : ∀ b ∈ after, next.slot b.start.key ≠ slot.val →
      ∃ a ∈ before, next.slot b.start.key = prior.slot a.start.key ∧
        (next.paused b.start.key).history = (prior.paused a.start.key).history)
    (first : ∀ b ∈ after, next.slot b.start.key = slot.val →
      childYieldCount (next.paused b.start.key).history = 1)
    (transcripts : ∀ b ∈ after, next.slot b.start.key = slot.val →
      ∀ i < (next.paused b.start.key).history.2.2.length, full slot i = replayTape (next.paused b.start.key).history i)
    (counter : ∀ b ∈ after, next.slot b.start.key = slot.val →
      let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full observed.time).2
      count^[ticks] (s,seen) = (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
        Function.update seen slot (seen slot+(next.paused b.start.key).history.2.2.length))),
    let out := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)
    ∃ later : BernsteinLedgerObservation P slots decomposition callback resume n m T ε G S full out.1 next out.2,
      later.time = ticks+observed.time) ∧
  (∀ (lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost : OnlineProgram)
    (regs : List (Bool × ℕ)) {rootCallback callback gate birth childPC bits floor slots limit n m T strength maxBirth dispatchLimit : ℕ}
    {ε η : ℝ} {B : ResourceBounds} {G rows : Graph} {S : Strategy} {ω : BucketTape}
    {s : InteractionState} {full unread : Fin (slots+1) → BucketTape}
    {scan : FrameScanState} {key id : ℕ} {rest : List PieceEdit} {final : List PieceBatch}
    {initial : Bool} {origin : ArithmeticState}
    (ready : SchedulerPassInvariant regs replayPre.length childPC bits 1 floor rows scan (.eraseEdge key id::rest) s)
    (logical : BernsteinReplayEdits scan (.eraseEdge key id::rest) final)
    (memory : BernsteinReplayMemory initial limit origin s.machine)
    (unique : (scan.batches.map fun b => b.start.key).Nodup)
    (kept : .remove key ∉ rest) (strengthPos : 1 ≤ strength) (accuracy : 0 < η)
    (tracked : ∀ r ∈ switchRegisters [] (configurableAdditiveProgram 2000 2001), r ∈ regs)
    (rowFits : maxBirth ≤ 2^bits)
    (logBase : s.machine.nr 38 = ledgerLogAddress bits floor 0) (logStride : s.machine.nr 41 = 8*2^bits)
    (rootStride : s.machine.nr 61 = 2*2^bits),
    bernstein59EraseSpec lead tail parkPre parkPost replayPre replayPost erasePre erasePost resumePre resumePost regs
      (rootCallback := rootCallback) (callback := callback) (gate := gate) (birth := birth) (childPC := childPC)
      (bits := bits) (floor := floor) (slots := slots) (limit := limit) (n := n) (m := m) (T := T)
      (strength := strength) (maxBirth := maxBirth) (dispatchLimit := dispatchLimit) (ε := ε) (η := η) (B := B)
      (G := G) (rows := rows) (S := S) (ω := ω) (s := s) (full := full) (unread := unread)
      (scan := scan) (key := key) (id := id) (rest := rest) (final := final) (initial := initial) (origin := origin)
      ready logical memory unique kept strengthPos accuracy tracked rowFits logBase logStride rootStride) ∧
  (∀ {P : OnlineProgram} {slots decomposition callback resume n m T mount lo hi ticks endAt time : ℕ}
    {ε : ℝ} {G : Graph} {S : Strategy} {full unread : Fin (slots+1) → BucketTape}
    {s : InteractionState} {selected : Fin (slots+1)} {before after : History}
    (observed : BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected before time)
    (position : BernsteinCheckpointTime P slots n m T ε G S full time (s,unread))
    (visit : SchedulerChildVisit P
      (fun i => ((bernsteinRoutedStep slots P n m T ε G S)^[i] (s,unread)).1)
      mount callback lo hi selected.val ticks endAt)
    (setup : BernsteinQuiet P slots n m T ε G S (s,unread) mount [decomposition,callback])
    (outsideRoot : decomposition < lo ∨ hi ≤ decomposition)
    (outsideCallback : callback < lo ∨ hi ≤ callback)
    (rootBefore : decomposition < callback) (beforeResume : endAt ≤ resume)
    (processed : visit.index < ticks)
    (returns : callback < ((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1.machine.pc)
    (ordinal : childYieldCount after = childYieldCount before+1)
    (moreDraws : before.2.2.length ≤ after.2.2.length)
    (transcript : ∀ i < after.2.2.length, full selected i = replayTape after i)
    (counter : let advance q x := onlineStep P n m 0 T ε G false S (fun _ => x) q
      let count := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots) advance full
      let seen := (bernsteinMonitorAt P slots decomposition callback n m T ε G S full time).2
      count^[ticks] (s,seen) =
        (((bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,unread)).1,
          Function.update seen selected (seen selected+(after.2.2.length-before.2.2.length)))),
    BernsteinSlotObservation P slots decomposition callback resume n m T ε G S full
      selected after (ticks+time)) := by sorry

end AdaptiveRefresh.Main.Reduction
