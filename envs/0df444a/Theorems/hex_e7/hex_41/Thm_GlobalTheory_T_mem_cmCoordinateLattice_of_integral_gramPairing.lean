-- Prove2me | Theorems.hex_e7.hex_41.Thm_GlobalTheory_T_mem_cmCoordinateLattice_of_integral_gramPairing
-- name    : GlobalTheory.T.mem_cmCoordinateLattice_of_integral_gramPairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:31:06.871654+00:00
-- url     : https://prove2.me/theorems/e7410539-564d-5615-bbb5-c8491b29b432
-- title:
--   T: mem cm Coordinate Lattice of integral gram Pairing
-- statement:
--   The T construction uses the mem cm Coordinate Lattice of integral gram Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCmCoordinateLatticeOfIntegralGramPairingStatement.lean#L7-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemCmCoordinateLatticeOfIntegralGramPairingStatement.lean#L7-L14

import Mathlib
import Definitions.hex_e2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairing
import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_ef.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCmCoordinateLatticeOfIntegralGramPairingStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_cmCoordinateLattice_of_integral_gramPairing : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0) (gP : Matrix (Fin p) (Fin p) (𝓞 E)) (gQ : Matrix (Fin 0) (Fin 0) (𝓞 E)),
    GlobalTheory.FlatCM.IsGram X gP gQ →
    ∀ barE : E →+* E, (∀ x : 𝓞 E, barE x = ((H.bar x : 𝓞 E) : E)) →
      ∀ d : Fin p → E, (∀ c ∈ GlobalTheory.FlatCM.HomLat.lat X, ∃ y : 𝓞 E, (y : E) = ∑ a, ∑ b, c a * (gP a b : E) * barE (d b)) →
        d ∈ GlobalTheory.FlatCM.HomLat.lat X := by sorry
