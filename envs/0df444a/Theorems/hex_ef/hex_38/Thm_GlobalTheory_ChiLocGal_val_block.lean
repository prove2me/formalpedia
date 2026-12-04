-- Prove2me | Theorems.hex_ef.hex_38.Thm_GlobalTheory_ChiLocGal_val_block
-- name    : GlobalTheory.ChiLocGal.val_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:19:10.608571+00:00
-- url     : https://prove2.me/theorems/ef383fcd-97f0-5d80-b81a-506ca75af7fb
-- title:
--   Chi Loc Gal: val block
-- statement:
--   The Chi Loc Gal construction uses the val block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormVEqAbsNorm.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormVEqAbsNorm.lean#L61-L70

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Definitions.hex_f2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormVEqAbsNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.ChiLocGal
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ChiLocGal.val_block {μ η : HChar E} {r : ℕ} {P : HeightOneSpectrum (𝓞 E)} {α z : ℂ}
    (hα : (((μ * η⁻¹).val P : ℂˣ) : ℂ) = α) (hz : z = α⁻¹ * (Real.sqrt (normV P) : ℂ) ^ (-(r : ℤ))) :
    (((GlobalTheory.GalChar.block μ η r).val P : ℂˣ) : ℂ) = z⁻¹ := by sorry
