-- Prove2me | Theorems.hex_dd.hex_db.Thm_GlobalTheory_LatAdelicBasis_exists_basis_hat
-- name    : GlobalTheory.LatAdelicBasis.exists_basis_hat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:21:45.514839+00:00
-- url     : https://prove2.me/theorems/dddb9c9f-96e3-5028-883e-e3ca934ed4cc
-- title:
--   Lat Adelic Basis: exists basis hat
-- statement:
--   The Lat Adelic Basis construction uses the exists basis hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L225-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeBasisHermitianSpace.lean#L225-L250

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_f2.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompletedLatticeEqAdelicCompletionAndGram
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_5d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatMulIntegral
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatAdelicBasis
open NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LatAdelicBasis.exists_basis_hat {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG)
    (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤) :
    ∃ β : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F), ∀ z : Fin n → GlobalTheory.AdLat.RA F E,
      z ∈ GlobalTheory.AdLat.hat F (L : Set (Fin n → E)) ↔
        ∀ i, ((β⁻¹).val *ᵥ fun a => Algebra.TensorProduct.comm F (FiniteAdeleRing (𝓞 F) F) E (z a)) i ∈
          Formalism.L2.Herm.intAf F E := by sorry
