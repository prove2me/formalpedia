-- Prove2me | Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_child_checkpoint_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T10:07:33.362153+00:00
-- url     : https://prove2.me/theorems/f715f423-ee44-5fea-a59f-fbc43dde4ac4
-- title:
--   Earlier child outputs inherit the final accuracy and work guarantees
-- statement:
--   Each observed child checkpoint has the guaranteed edge support, additive error, size, and work bound. The initial sampler report describes the live pieces and respects the record budget, and subsequent edits preserve the piece correspondence.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_child_checkpoint_specifications :
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (hs : Successful P B n globalM 0 T η G true S accuracy ω),
    ∃ (first : Snapshot), (first.work : ℝ) ≤ initBudget B n globalM η ∧
      ∀ (i j : ℕ) (o : Snapshot),
        (interaction P n globalM 0 T η G true S ω i).outputs[j]? = some o →
        ReweightedSubgraph n o.G o.H ∧
        accuracy o.G o.H ∧
        (o.H.length : ℝ) ≤ sizeBudget B n globalM η ∧
        (o.work : ℝ) - first.work ≤ updateBudget B globalM j η) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n m T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    {accuracy : Graph → Graph → Prop}
    (success : Successful P B n m 0 T η G true S accuracy ω)
    {birthTick tick index : ℕ} {birth current : Snapshot}
    (birthSeen : (interaction P n m 0 T η G true S ω birthTick).outputs[0]? = some birth)
    (currentSeen : (interaction P n m 0 T η G true S ω tick).outputs[index]? = some current),
    (birth.work : ℝ) ≤ initBudget B n m η ∧
      (current.work : ℝ)-birth.work ≤ updateBudget B m index η) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds}
    {n globalM T : ℕ} {η : ℝ} {G : Graph} {S : Strategy} {ω : ℕ → ℝ}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length ≤ globalM)
    (hs : AdditiveChildSuccess P B n globalM T η G S ω),
    Successful P B n globalM 0 T η G true S
      (fun G' H => opNorm (laplacian n H - laplacian n G') ≤ η * initialMaxDegree n G) ω) ∧
  (∀ {B : ResourceBounds}
    {n globalM : ℕ} {η : ℝ} {G : Graph}
    (hB : PositiveBounds B) (hη : 0 < η) (hCap : G.length < globalM),
    localAdditiveInitBudget B n globalM η G < initBudget B n globalM η) ∧
  (∀ (P : OnlineProgram) (B : ResourceBounds)
    (n m T d : ℕ) (η c : ℝ) (G : Graph) (S : Strategy) (hc : 0 ≤ c)
    (scale : max 2 m ≤ (max 2 G.length)^d)
    (child : successLowerBound G.length ((d : ℝ)*c) ≤ continuousTapeLaw
      {ω | Successful P B n G.length 0 T η G true S
        (fun live H => opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G) ω}),
    successLowerBound m c ≤ continuousTapeLaw
      {ω | AdditiveChildSuccess P B n G.length T η G S ω}) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hB : PositiveBounds B) (hη : 0 ≤ η),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤ η*initialMaxDegree p.parent.length p.birth ∧
    (H.length : ℝ) ≤ B.sizeConstant*logCapacity m^B.sizeLogExponent*η⁻¹^B.sizeAccuracyExponent*p.parent.length) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η A : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (hSize : sizeBudget B p.parent.length v.capacity η ≤ A*p.parent.length),
    ReweightedSubgraph p.parent.length p.live H ∧
    opNorm (laplacian p.parent.length H - laplacian p.parent.length p.live) ≤
      η*initialMaxDegree p.parent.length p.birth ∧
      (H.length : ℝ) ≤ A*p.parent.length) ∧
  (∀ {P : OnlineProgram} {B : ResourceBounds} {m : ℕ}
    {η : ℝ} {p : ExpanderPiece} {H : Graph} (v : ChildCheckpoint P B m η p H)
    (decremental : p.live.Sublist p.birth),
    H.length ≤ p.birth.length) ∧
  (∀ (b : PieceBatch) (live : b.checkpoint.live.Sublist b.checkpoint.birth),
    SamplerMatchesPiece b b.initialSampler) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edit : PieceEdit),
    List.Forall₂ SamplerMatchesPiece (advancePieceBatches pieces edit) (advancePieceBatches samplers edit)) ∧
  (∀ (batches : List PieceBatch),
    (initialSamplerEdits batches).foldl advancePieceBatches [] = batches.map PieceBatch.initialSampler) ∧
  (∀ (batches : List PieceBatch),
    ∀ edit ∈ initialSamplerEdits batches, edit.isBirth) ∧
  (∀ (tag dimensions : Edge) (parents edges rest : Graph) (fuel : ℕ)
    (birth : tag.id = 2) (parentCount : dimensions.id = parents.length) (edgeCount : dimensions.u = edges.length),
    decodeEdits (fuel+1) (tag::dimensions::(parents++(edges++rest))) =
      (decodeEdits fuel rest).map (PieceEdit.create tag.u (parents.map Edge.id)
        (edges.map fun e => {e with weight := 1}) :: ·)) ∧
  (∀ (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live),
    decodeEdits (initialSamplerReport batches).length (initialSamplerReport batches) =
      some (initialSamplerEdits batches)) ∧
  (∀ (batches : List PieceBatch)
    (unit : ∀ b ∈ batches, UnweightedInput b.checkpoint.live),
    (initialSamplerReport batches).length = frameRecordCount (initialSamplerEdits batches)) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {G : Graph} {pieces : List PieceBatch}
    (valid : ValidDecomposition C φ n m G (pieces.map PieceBatch.checkpoint))
    {key : ℕ} {labels : List ℕ} {edges : Graph}
    (birth : PieceEdit.create key labels edges ∈ initialSamplerEdits pieces),
    ValidGraph labels.length edges ∧ UnweightedInput edges) ∧
  (∀ (edits : List PieceEdit),
    frameRecordCount (initialSamplerEdits (edits.foldl advancePieceBatches [])) ≤ frameRecordCount edits) ∧
  (∀ {pieces samplers : List PieceBatch}
    (matched : List.Forall₂ SamplerMatchesPiece pieces samplers) (edits : List PieceEdit),
    List.Forall₂ SamplerMatchesPiece (edits.foldl advancePieceBatches pieces)
      (edits.foldl advancePieceBatches samplers)) := by sorry

end AdaptiveRefresh.Main.Reduction
