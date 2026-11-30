-- Prove2me | Theorems.hex_e2.hex_27.Thm_PI_OmLocU_Orb_orbAll_of_orthoB
-- name    : PI.OmLocU.Orb.orbAll_of_orthoB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:50:29.717688+00:00
-- url     : https://prove2.me/theorems/e227eb9d-1574-4e7b-83be-6a2e0108bcf8
-- title:
--   Orb: orb All of ortho B
-- statement:
--   The Orb construction uses the orb All of ortho B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L274-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalUnitaryOrbits/OrbAllOfOrthoB.lean#L274-L276

import Mathlib
import Definitions.hex_8a.hex_db.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ProdEta
import Definitions.hex_16.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_OrbAllOfOrthoB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU PI.OmLocU.Orb
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))

theorem PI.OmLocU.Orb.orbAll_of_orthoB (a : ℕ) (Y : TupV (E := E) v n a) (hS : OSub (E := E) v) (hM : OSmul v Λ)
    (hO : OrthoB σ J ψ v Λ a Y) : OrbAll σ J ψ v Λ a Y := by sorry
