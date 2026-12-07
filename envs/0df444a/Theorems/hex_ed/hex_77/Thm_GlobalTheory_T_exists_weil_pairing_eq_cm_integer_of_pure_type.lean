-- Prove2me | Theorems.hex_ed.hex_77.Thm_GlobalTheory_T_exists_weil_pairing_eq_cm_integer_of_pure_type
-- name    : GlobalTheory.T.exists_weil_pairing_eq_cm_integer_of_pure_type
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:04:07.579369+00:00
-- url     : https://prove2.me/theorems/ed77a9dd-f0d5-5da8-9a81-1e7f75d17842
-- title:
--   T: exists weil pairing eq cm integer of pure type
-- statement:
--   The T construction uses the exists weil pairing eq cm integer of pure type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureTypeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureTypeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilPairingEqCmIntegerOfPureType
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_ef.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilPairingEqCmIntegerOfPureTypeStatement
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_weil_pairing_eq_cm_integer_of_pure_type : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (A B : PAT H (Sp ℂ)) (p q : ℕ), p + q = 1 → (∀ τ : 𝓞 E →+* ℂ, (τ H.rt = H.rt0 → LieMult A.t.act (𝟙 (Sp ℂ)) τ p) ∧ (τ H.rt ≠ H.rt0 → LieMult A.t.act (𝟙 (Sp ℂ)) τ q)) → ∀ (f₁ f₂ : A.t.G ⟶ B.t.G), Serre.IsLinearHom A.t.act B.t.act f₁ → Serre.IsLinearHom A.t.act B.t.act f₂ → ∃ g : 𝓞 E, WeilEq B.t.PP.L f₁ f₂ A.t.PP.L (A.t.act.act g) (𝟙 _) (𝟙 (Sp ℂ)) := by sorry
