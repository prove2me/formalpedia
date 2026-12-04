-- Prove2me | Theorems.hex_f4.hex_5f.Thm_PositivityTheory_ThKG_Leaves_nzV
-- name    : PositivityTheory.ThKG.Leaves.nzV
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:53.637598+00:00
-- url     : https://prove2.me/theorems/f45fbe9a-7fb2-57db-a12b-11f90e29bce8
-- title:
--   Leaves: nz V
-- statement:
--   The Leaves construction uses the nz V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L138-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/ConeHypotheses/CtSmallCone.lean#L138-L152

import Definitions.hex_3d.hex_27.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_KeyAOf
import Definitions.hex_89.hex_d1.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_CtSmallCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Leaves
variable (L : Leaves)
include L
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
  {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}

theorem PositivityTheory.ThKG.Leaves.nzV (t : IsTriple B G X om om') (hq : 1 ≤ G.q) (hB : Below (G.p + G.q)) : ∃ Φ ∈ PolData B G.M, G.M.I om Φ ≠ 0 := by sorry
