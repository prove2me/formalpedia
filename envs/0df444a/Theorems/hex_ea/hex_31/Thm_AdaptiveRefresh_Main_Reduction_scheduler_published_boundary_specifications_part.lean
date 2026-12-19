-- Prove2me | Theorems.hex_ea.hex_31.Thm_AdaptiveRefresh_Main_Reduction_scheduler_published_boundary_specifications_part
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_published_boundary_specifications_part
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-17T01:23:19.094747+00:00
-- url     : https://prove2.me/theorems/ea31a4ba-4da1-5e43-a200-f3f49def87c1
-- title:
--   The installed publication boundaries give the certified dense execution
-- statement:
--   The first and later replay boundaries give a full checkpoint path for the initialized program and discharge its dense scheduling guarantee.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_7c.hex_d3.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseBoundariesBatch

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedVariables false

open VehicleRoutingSurvey.Routing

open private publicationSnapshot from Definitions.hex_ab.hex_84.Def_AdaptiveRefresh_Main_Reduction_SchedulerCheckpointBatch
open private capacityLogFactor from Definitions.hex_e1.hex_47.Def_AdaptiveRefresh_Main_Reduction_SchedulerParameters

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_published_boundary_specifications_part :
  (∀ (P pre post child : OnlineProgram) (regs : List (Bool × ℕ))
    (n m T resume slots maxBirth : ℕ) (C φ ε A : ℝ) (B samplerBounds : ResourceBounds)
    (G : Graph) (S : Strategy) (ω : BucketTape) (tapes : Fin (slots+1) → BucketTape)
    (layout : P = pre ++ schedulerPublishCode pre.length resume regs ++ post)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop)
    (startupRun :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∃ ticks,
        let arrived := step^[ticks] (({G := G} : InteractionState),tapes)
        let frame := publicationSnapshot arrived.1
        arrived.1.outputs = [] ∧ (frame.work : ℝ) ≤ initBudget B n m ε ∧
          Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
          carry frame frame (step arrived))
    (unitUpdate :
      let step := bernsteinRoutedStep slots P n m T ε G S
      ∀ first prior state, BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
        state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
        ∀ add id u v, state.1.message = forwardedMessage add id u v 1 →
          state.1.outputs.length < T+1 ∧
          ∃ ticks,
            let arrived := step^[ticks] state
            let frame := publicationSnapshot arrived.1
            arrived.1.outputs = state.1.outputs ∧
              (frame.work : ℝ)-first.work ≤ updateBudget B m state.1.outputs.length ε ∧
              Nonempty (BernsteinPublishReady pre child regs C φ ε A samplerBounds n m maxBirth arrived.1) ∧
              carry first frame (step arrived)),
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S : Strategy}
    {s : InteractionState} {tapes : Fin (slots+1) → BucketTape} (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority),
    ∃ ticks, let t := (bernsteinRoutedStep slots P n m T ε G S)^[ticks] (s,tapes)
      t.1 = {s with machine := t.1.machine,work := s.work+ticks} ∧ t.2 = tapes ∧ t.1.machine.nr 63 = 2 ∧
        StoredChild regs (atContext t.1.machine 1) ready.root ∧
        ticks = bernsteinReplayExitTicks s.machine ∧
        SchedulerRootRestoreFrame s.machine t.1.machine ∧
        ∃ next : BernsteinPublishReady publishPre (RAMImplementation.sampledRefreshProgram strength) regs C φ ε A B n m maxBirth t.1,
          next.pieces = ready.pieces ∧ next.samplers = ready.samplers ∧
            BernsteinSamplerArchive strength maxBirth slots B (ε*φ^5/(2*C^2)) next.ledger t.2 authority ∧
            next.ledger.slot = ready.cursor.pieces.slot ∧ next.ledger.paused = ready.cursor.pieces.paused) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {tapes : Fin (slots+1) → BucketTape} {first : Bool} {origin : ArithmeticState}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory first limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (oneFrame : root.outputs.length = s.outputs.length+1)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = s.outputs++[frame] ∧ out.1.work = s.work+(ticks+1) ∧ out.1.work = frame.work ∧ out.2 = tapes ∧
      BernsteinAfterPublication publishPre n m frame out.1 ∧ Nonempty (DenseFrameAssembly C φ ε A n m frame) ∧
      (∃ carried : BernsteinPublishedState decomposer entry regs C φ ε B slots n m T maxBirth strength G strategy tape
        frame out.1 out.2 authority, carried.root = root ∧ carried.pieces = ready.pieces ∧ carried.samplers = ready.samplers ∧
          carried.rootYield.tick = rootYield.tick ∧ carried.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
          BernsteinLedgerPublicationMatch ready.cursor.pieces carried.ledger) ∧
      BernsteinReplayMemory false limit out.1.machine out.1.machine ∧ out.1.machine.nr 63 = 2 ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate adminRate birthRate eraseRate elapsed : ℕ}
    {ε C φ A : ℝ} {B : ResourceBounds} {G : Graph} {S strategy : Strategy} {tape : BucketTape}
    {s root : InteractionState} {full tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {nativeFirst : Snapshot}
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory true limit origin s.machine)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (rootOutput : root.outputs = [nativeFirst]) (initialGraphUnit : UnweightedInput G) (empty : s.outputs = [])
    (allocated : s.machine.nr 59 ≤ 2+nativeFirst.H.length)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reach : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (({G := G} : InteractionState),full) = (s,tapes)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = [frame] ∧ frame.work = s.work+(ticks+1) ∧
      (∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate adminRate birthRate eraseRate G S strategy tape full frame frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = List.replicate (out.1.machine.nr 59-2) ⟨0,0,0,0⟩) ∧
      out.1.machine.nr 59 = s.machine.nr 59 ∧ SchedulerRootRestoreFrame s.machine out.1.machine) ∧
  (∀ {P replayPre replayPost gatePre gatePost restorePre restorePost publishPre publishPost decomposer : OnlineProgram}
    {regs : List (Bool × ℕ)} {erase birth bits floor slots n m T maxBirth strength childPC entry resume limit : ℕ}
    {rootRate birthRate eraseRate elapsed : ℕ} {ε C φ A : ℝ} {B : ResourceBounds}
    {G : Graph} {S strategy : Strategy} {tape : BucketTape} {oldState s root : InteractionState}
    {full oldUnread tapes : Fin (slots+1) → BucketTape} {origin : ArithmeticState}
    {authority : Option (ℕ → Strategy → BucketTape → Prop)} {first prior sourceFrame : Snapshot}
    (old : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
      rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first prior oldState oldUnread authority)
    (ω : BucketTape)
    (replay : P = replayPre++(schedulerFrameReplayCode replayPre.length gatePre.length erase birth).map .core++replayPost)
    (gate : P = gatePre++[.core (.natConst 8 1),.core (.natBranch 63 8 restorePre.length publishPre.length)]++gatePost)
    (restore : P = restorePre++(schedulerInitialRestoreCode restorePre.length publishPre.length).map .core++restorePost)
    (publish : P = publishPre++schedulerPublishCode publishPre.length resume regs++publishPost)
    (ready : BernsteinReplayExit replayPre.length regs C φ ε A B bits floor slots n m maxBirth strength childPC s tapes authority)
    (mem : BernsteinReplayMemory false limit origin s.machine) (tag : s.machine.nr 63 = 2)
    (rootYield : BernsteinSourceYield decomposer n m T φ G strategy tape root)
    (hasRoot : ready.root = root.machine) (sameGraph : root.G = s.G)
    (source : BernsteinSourceContinuation decomposer n m T C φ G strategy tape root ready.pieces)
    (unitPrefix : ∀ i ≤ rootYield.tick, UnweightedInput (interaction decomposer n m 0 T φ G false strategy tape i).G)
    (reported : root.outputs = old.publication.root.outputs++[sourceFrame]) (publicUnchanged : s.outputs = oldState.outputs)
    (nonnegative : 0 ≤ ε*φ^5/(2*C^2))
    (beforeRoot : BernsteinRootBuffers decomposer entry regs n m φ G origin root.machine)
    (prefixFrame : BernsteinRootBufferFrame beforeRoot.buffer origin s.machine)
    (metadata : metadataHead (atContext origin 1)+9 ≤ origin.nr 56)
    (reached : (bernsteinRoutedStep slots P n m T ε G S)^[elapsed] (oldState,oldUnread) = (s,tapes))
    {editCount retired nativeTicks rootTicks scanTicks childTicks : ℕ}
    (accounts : SchedulerFrameAccounts birthRate eraseRate (old.charge.accounts.map ChildWorkAccount.records).sum
      (old.charge.accounts.map ChildWorkAccount.work).sum sourceFrame.H.length childTicks (s.machine.nr 59))
    (allocated : s.machine.nr 59 ≤ oldState.machine.nr 59+sourceFrame.H.length)
    (nativeBefore : old.nativeFirst.work ≤ old.publication.root.work)
    (nativeWork : root.work = old.publication.root.work+nativeTicks)
    (preWork : oldState.work ≤ s.work)
    (preBudget : s.work ≤ oldState.work+rootTicks+scanTicks+childTicks+2)
    (bitPositive : 0 < bits) (edits : editCount ≤ sourceFrame.H.length) (retire : retired ≤ sourceFrame.H.length+1)
    (rootCharge : rootTicks ≤ rootRate*(nativeTicks+1))
    (scans : scanTicks ≤ (28*bits+158)*editCount+(8*bits+75)*retired+(8*bits+25)),
    let step := bernsteinRoutedStep slots P n m T ε G S
    let ticks := bernsteinReplayExitTicks s.machine
    let before := step^[ticks] (s,tapes)
    let out := step before
    let frame := publicationSnapshot before.1
    out.1.outputs = oldState.outputs++[frame] ∧
      out.1.work = frame.work ∧ out.1.work = s.work+(ticks+1) ∧ out.1.machine.nr 59 = s.machine.nr 59 ∧
      SchedulerRootRestoreFrame s.machine out.1.machine ∧
      ∃ current : BernsteinPublicCheckpoint P decomposer entry regs C φ ε B slots n m T maxBirth strength limit
        rootRate (256*(bits+1)) birthRate eraseRate G S strategy tape full first frame out.1 out.2 authority,
        current.publication.root = root ∧ current.publication.rootBuffers.buffer.nr = beforeRoot.buffer.nr ∧
        BernsteinLedgerPublicationMatch ready.cursor.pieces current.publication.ledger ∧
        current.charge.accounts = accounts.charge.accounts) ∧
  (∀ {authority : Option (ℕ → Strategy → BucketTape → Prop)}
    (decomposer : OnlineProgram) (C K samplingK d slots n m T maxBirth strength : ℕ)
    (ε A : ℝ) (B samplerBounds : ResourceBounds) (G : Graph) (S : Strategy) (ω : BucketTape)
    (tapes : Fin (slots+1) → BucketTape)
    (nonnegative : 0 ≤ ε*(schedulerConductance K m)^5/(2*(C : ℝ)^2))
    (zeroBudget : (0 : ℝ) ≤ updateBudget B m 0 ε)
    (carry : Snapshot → Snapshot → (InteractionState × (Fin (slots+1) → BucketTape)) → Prop),
    let child := configurableAdditiveProgram 2000 2001
    let regs := schedulerRegisters decomposer child
    let entry := (schedulerInitializedPrefix C K d).length+(schedulerBootCode 0 samplingK 0).length
    let coordinator := (entry+schedulerBodyLength decomposer)+schedulerBodyLength child
    let loc := schedulerCoordinatorLocations coordinator (schedulerReturnTargets entry decomposer child) regs
      schedulerRetireHandler schedulerReconcileHandler
    let P := bernsteinInitializedSchedulerProgram C K samplingK d decomposer
    let φ := schedulerConductance K m
    let bits := (d+1)*capacityBits m
    let floor := 32*2^bits
    let step := bernsteinRoutedStep slots P n m T ε G S
    (∃ ticks childPC, let exit := step^[ticks] (({G := G} : InteractionState),tapes)
      let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
      Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
        exit.1 exit.2 authority) ∧ exit.1.outputs = [] ∧
      ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ) ≤ initBudget B n m ε ∧
      carry (publicationSnapshot atYield.1) (publicationSnapshot atYield.1) (step atYield)) →
    (∀ pre : OnlineProgram, pre.length = loc.publish → ∀ first prior state,
      BernsteinAfterPublication pre n m prior state.1 → carry first prior state →
      state.1.done = false → ValidGraph n state.1.G → state.1.G.length ≤ m → UnweightedInput state.1.G →
      ∀ add id u v, state.1.message = forwardedMessage add id u v 1 → state.1.outputs.length < T+1 ∧
        ∃ ticks childPC, let exit := step^[ticks] state
          let atYield := step^[bernsteinReplayExitTicks exit.1.machine] exit
          Nonempty (BernsteinReplayExit loc.replay regs C φ ε A samplerBounds bits floor slots n m maxBirth strength childPC
            exit.1 exit.2 authority) ∧ exit.1.outputs = state.1.outputs ∧
          ((exit.1.work+bernsteinReplayExitTicks exit.1.machine+1 : ℕ) : ℝ)-first.work ≤
            updateBudget B m state.1.outputs.length ε ∧ carry first (publicationSnapshot atYield.1) (step atYield)) →
    Nonempty (BernsteinFramePath slots P B C φ ε A n m T G S tapes)) ∧
  (∀ (realize : Bernstein59InstalledBoundaries),
    BernsteinInitializedExecution) ∧
  (∀ (reference : BernsteinSamplerReference)
    (runtime : Bernstein59InstalledBoundaries),
    bernsteinTheorem58 → DecrementalExpanderSparsification → DenseUnweightedScheduler) := by sorry

end AdaptiveRefresh.Main.Reduction
