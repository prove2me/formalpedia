-- Prove2me | Theorems.hex_eb.hex_cc.Thm_LevelTowerAlt_index_abstract
-- name    : LevelTowerAlt.index_abstract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:20.955258+00:00
-- url     : https://prove2.me/theorems/ebcc901d-16d1-5da0-8bc7-b13e2b6d8cd0
-- title:
--   Level Tower Alt: index abstract
-- statement:
--   The Level Tower Alt construction uses the index abstract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L109-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L109-L142

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
variable {s : Ψ ⊕ Ψ} {r k : ℕ} {w : Fin r → V} {q : Fin k → A.Λ}

theorem LevelTowerAlt.index_abstract {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {B₁ B₂ M T : Submodule R N}
    (hTM : T ≤ M) (hB₂M : B₂ ≤ M) (hB₁T : ∀ x ∈ B₁, x ∈ M → x ∈ T) (k1 : (B₁ ⊔ B₂) ⊓ T = B₁ ⊓ T) :
    (B₁ ⊔ B₂).toAddSubgroup.relIndex M.toAddSubgroup =
      B₁.toAddSubgroup.relIndex T.toAddSubgroup * (T ⊔ B₂).toAddSubgroup.relIndex M.toAddSubgroup ∧
    M.toAddSubgroup.relIndex (B₁ ⊔ B₂).toAddSubgroup = T.toAddSubgroup.relIndex B₁.toAddSubgroup := by sorry
