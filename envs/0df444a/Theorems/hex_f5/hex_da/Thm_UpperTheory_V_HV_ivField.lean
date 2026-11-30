-- Prove2me | Theorems.hex_f5.hex_da.Thm_UpperTheory_V_HV_ivField
-- name    : UpperTheory.V.HV.ivField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:30:04.119568+00:00
-- url     : https://prove2.me/theorems/f5da29e9-6dd0-537f-aefa-29c01e9d3057
-- title:
--   HV: iv Field
-- statement:
--   The HV construction uses the iv Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/IvField.lean#L32-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/IvField.lean#L32-L82

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_bb.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LayerLevel
import Definitions.hex_42.hex_7b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_AbLevel
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_66.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_ExistsNumberFieldIsAbFieldFinrankEqDeg
import Definitions.hex_3b.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_layerex
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
import Definitions.hex_fb.hex_6d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_IvField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.ivField :
    ∀ (χ : PChar) (l : ℕ) [Fact l.Prime] (j : ℕ), l ≠ 2 → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω],
      ∃ (L₀ : Type) (_ : Field L₀) (_ : NumberField L₀) (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L₀ L₁) (_ : Algebra L₁ Ω)
        (_ : IsAlgClosure L₁ Ω) (_ : IsAbelianGalois ℚ L₁), IsAbField (Lchi χ l) L₀ ∧ IsLayer l j L₀ L₁ ∧ Module.finrank ℚ L₁ ≤ l * χ.N * l ^ j ∧
        ∀ (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (ψ : DirichletCharacter O N), ψ.conductor ∣ χ.N → galOf ℚ L₁ Ω ≤ (Chr.dirG ℚ Ω ψ).ker := by sorry
