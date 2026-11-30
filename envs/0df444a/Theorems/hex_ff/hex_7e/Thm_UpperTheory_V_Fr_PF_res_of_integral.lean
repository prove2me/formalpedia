-- Prove2me | Theorems.hex_ff.hex_7e.Thm_UpperTheory_V_Fr_PF_res_of_integral
-- name    : UpperTheory.V.Fr.PF.res_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:51:42.729309+00:00
-- url     : https://prove2.me/theorems/ff7eb45c-1387-5bbf-b58c-3294afc505b7
-- title:
--   PF: res of integral
-- statement:
--   The PF construction uses the res of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PointField.lean#L53-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/PointField.lean#L53-L113

import Definitions.hex_1c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AlgVring
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AddMulSelfEqOfOrthogonalIdempotents
import Definitions.hex_f4.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Imports
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
import Definitions.hex_d3.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_PointField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O]
  {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}

theorem UpperTheory.V.Fr.PF.res_of_integral (hF : F.Ok C₀) (hn : n = 2 ∨ n = 3) (C : Type) [CommRing C] [Algebra O C] [IsCO O C]
    (K : Type) [CommRing K] [Algebra C K] (hinj : Function.Injective (algebraMap C K)) (ρ : NRep F n K)
    (hI : Integral O C ρ) :
    (∀ g i, ∃ c : C, algebraMap C K c = ρ.r g i i ∧
      res O C c = ((F.Ψ g ^ w n i : (ResidueField O)ˣ) : ResidueField O)) ∧
    ∀ i j, i ≠ j → ∀ x ∈ Submodule.span C (Set.range fun g => ρ.r g i j),
      ∀ y ∈ Submodule.span C (Set.range fun g => ρ.r g j i), ∃ c ∈ maximalIdeal C, algebraMap C K c = x * y := by sorry
