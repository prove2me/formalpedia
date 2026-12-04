-- Prove2me | Theorems.hex_f8.hex_8f.Thm_PositivityTheory_ThKEnd_split_trans
-- name    : PositivityTheory.ThKEnd.split_trans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:40:31.68326+00:00
-- url     : https://prove2.me/theorems/f88f1d72-3cc0-564f-94f1-56213ca6827c
-- title:
--   Th KEnd: split trans
-- statement:
--   The Th KEnd construction uses the split trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L182-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/TowerCodimensionTwo.lean#L182-L186

import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_87.hex_db.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_TowerCodimensionTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}

theorem PositivityTheory.ThKEnd.split_trans {n : ℕ} {Y : Spc F E n} (M : Model σ Y G.W) (o : Rep σ Y G.W) {d₁ : ℕ} {W₁ : Spc F E d₁}
    {H' : Plane E (a + a') d₁} {Φ fa fb} (h : Split2 W₁ H' X (M.I o Φ) fa fb) (k : UA σ G.W.J) :
    Split2 W₁ H' X (M.I o (o (1, k) Φ)) (fun x => fa (x * k)) fun x => fb (x * k) := by sorry
