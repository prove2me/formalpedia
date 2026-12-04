-- Prove2me | Theorems.hex_e4.hex_72.Thm_GlobalTheory_PlaneSkew_isLattice_lowLat
-- name    : GlobalTheory.PlaneSkew.isLattice_lowLat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:08.04786+00:00
-- url     : https://prove2.me/theorems/e472215a-5e43-545e-a359-cff99fda6978
-- title:
--   Plane Skew: is Lattice low Lat
-- statement:
--   The Plane Skew construction uses the is Lattice low Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLatticeSublatticePullbackAlongEmbedding.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLatticeSublatticePullbackAlongEmbedding.lean#L23-L47

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_e6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsBisRest
import Definitions.hex_55.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeSublatticePullbackAlongEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
open GlobalTheory GlobalTheory.PlaneSkew

theorem GlobalTheory.PlaneSkew.isLattice_lowLat : ∀ (E : Type) [Field E] [NumberField E] (n n₁ : ℕ) (L : Submodule (𝓞 E) (Fin n → E))
    (ι : Matrix (Fin n) (Fin n₁) E), L.IsLattice E → Function.Injective ι.mulVec → (lowLat ι L).IsLattice E := by sorry
