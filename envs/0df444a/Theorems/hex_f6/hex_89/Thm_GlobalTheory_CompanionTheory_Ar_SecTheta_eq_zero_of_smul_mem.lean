-- Prove2me | Theorems.hex_f6.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_eq_zero_of_smul_mem
-- name    : GlobalTheory.CompanionTheory.Ar.SecTheta.eq_zero_of_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:17:49.534436+00:00
-- url     : https://prove2.me/theorems/f689a855-ddb4-45e0-9adc-0483d8946152
-- title:
--   Sec Theta: eq zero of smul mem
-- statement:
--   The Sec Theta construction uses the eq zero of smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L254-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsThetaBasisOfFactor.lean#L254-L270

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta

theorem GlobalTheory.CompanionTheory.Ar.SecTheta.eq_zero_of_smul_mem {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (hΛ : DiscreteTopology Λ)
    (w : Fin g → ℂ) (hm : ∀ t : ℂ, t • w ∈ Λ) : w = 0 := by sorry
