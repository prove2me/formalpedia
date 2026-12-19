-- Prove2me | Theorems.hex_ea.hex_ab.Thm_UpperTheory_V_Z_Win_quadFamSplit
-- name    : UpperTheory.V.Z.Win.quadFamSplit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:09:19.567041+00:00
-- url     : https://prove2.me/theorems/eaab815a-3a76-58b3-b30c-b0c83bfbf5b9
-- title:
--   Win: quad Fam Split
-- statement:
--   The Win construction uses the quad Fam Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/QuadraticCharpolySplitting/QuadFamSplit.lean#L96-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/QuadraticCharpolySplitting/QuadFamSplit.lean#L96-L130

import Definitions.hex_48.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_CentralResidueGroups_EqOfRes
import Definitions.hex_6b.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_QuadraticCharpolySplitting_QuadFamSplit
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c7.hex_b9.Thm_PI_SqfPrimeFactor_W_card_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Bc UpperTheory.V.Z.Bc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Win

theorem UpperTheory.V.Z.Win.quadFamSplit (l : ℕ) [hl : Fact l.Prime] (N : ℕ) :
    ∃ (K : Fin N → Type) (_ : ∀ i, Field (K i)) (_ : ∀ i, NumberField (K i)) (_ : ∀ i, IsCMField (K i)),
      (∀ i, Module.finrank ℚ (K i) = 2) ∧ (∀ i j, i ≠ j → IsCoprime (discr (K i)) (discr (K j))) ∧
      ∀ i, ∃ (p c : ℕ) (δ : K i), 0 < p ∧ p + 1 = 4 * l * c ∧ δ ^ 2 = -(p : K i) := by sorry
