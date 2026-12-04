-- Prove2me | Theorems.hex_ed.hex_93.Thm_GlobalTheory_CobHom_coeff_prod_addLaw
-- name    : GlobalTheory.CobHom.coeff_prod_addLaw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:51:03.616404+00:00
-- url     : https://prove2.me/theorems/ed9333c1-44ce-5d02-ac9d-3d808c435630
-- title:
--   Cob Hom: coeff prod add Law
-- statement:
--   The Cob Hom construction uses the coeff prod add Law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L90-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomial.lean#L90-L176

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_0a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawLinearCoeffAdditive
import Definitions.hex_f1.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryEqAdditiveLeadingTerms
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial
import Theorems.hex_fe.hex_cc.Thm_GlobalTheory_HomogCob_coeff_prod_addLaw
import Theorems.hex_a2.hex_02.Thm_GlobalTheory_LeadSubst_Near_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.CobHom
open GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.CobHom.coeff_prod_addLaw (d n : ℕ) : ∀ α : Fin d →₀ ℕ, α.degree = n → ∀ a e : Fin d →₀ ℕ,
    coeff (Finsupp.sumElim a e) (α.prod fun s m => addLaw R d s ^ m) =
      if a + e = α then ((∏ s, (α s).choose (a s) : ℕ) : R) else 0 := by sorry
