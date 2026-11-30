-- Prove2me | Theorems.hex_db.hex_61.Thm_LevelTowerAlt_index_quot
-- name    : LevelTowerAlt.index_quot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:07.565735+00:00
-- url     : https://prove2.me/theorems/db6135f5-65ee-5034-b4cf-e51f0b8a440f
-- title:
--   Level Tower Alt: index quot
-- statement:
--   The Level Tower Alt construction uses the index quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L144-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L144-L185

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

theorem LevelTowerAlt.index_quot {R N N' : Type} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    {Λ M T : Submodule R N} (f : Λ →ₗ[R] N') (hM : M ≤ Λ) {k : ℕ} (q : Fin k → Λ) (hq : ∀ c, (q c : N) ∈ M)
    (hT : ∀ x : Λ, (x : N) ∈ M → (f x = 0 ↔ (x : N) ∈ T)) :
    (T ⊔ Submodule.span R (Set.range fun c => (q c : N))).toAddSubgroup.relIndex M.toAddSubgroup =
      (Submodule.span R (Set.range fun c => f (q c))).toAddSubgroup.relIndex
        ((M.comap Λ.subtype).map f).toAddSubgroup := by sorry
