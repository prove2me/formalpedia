-- Prove2me | Theorems.hex_e7.hex_6b.Thm_GlobalTheory_QSA_FujisakiQ_exists_rat_mem
-- name    : GlobalTheory.QSA.FujisakiQ.exists_rat_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:25:50.762441+00:00
-- url     : https://prove2.me/theorems/e76b66bd-2cb2-5c1d-ad51-589f0852af43
-- title:
--   Fujisaki Q: exists rat mem
-- statement:
--   The Fujisaki Q construction uses the exists rat mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L115-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FujisakiDivisionQuaternionAlgebraModCentre.lean#L115-L134

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_d3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMinkowskiExistsShortRationalVectorStatement
import Definitions.hex_91.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FujisakiDivisionQuaternionAlgebraModCentre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.QSA GlobalTheory.QSA.FujisakiQ
variable {F : Type} [Field F] [NumberField F] {a b : F}

theorem GlobalTheory.QSA.FujisakiQ.exists_rat_mem (B : Set (Fin 4 → AF F))
    (hB : ∀ g : Matrix (Fin 4) (Fin 4) (AF F), IsUnit g.det → (∃ u : (AF F)ˣ, (u : AF F) = g.det ∧
      (GroundTheory.Global.IdeleGroup.ideleModule F u : ℝ) ≤ 1) →
      ∃ ξ : Fin 4 → F, ξ ≠ 0 ∧ g *ᵥ (fun i => algebraMap F (AF F) (ξ i)) ∈ B)
    (hdiv : ∀ x : ℍ[F, a, b], nrm x = 0 → x = 0)
    (w : DA F a b) (u : (AF F)ˣ) (hu : (u : AF F) = nrm w)
    (hmod : GroundTheory.Global.IdeleGroup.ideleModule F u = 1) :
    ∃ δ : ℍ[F, a, b], nrm δ ≠ 0 ∧ w * rat δ ∈ ofCoords '' B := by sorry
