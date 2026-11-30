-- Prove2me | Theorems.hex_e4.hex_7b.Thm_Formalism_L2_PairingIndexBounds_Rec_gh_read_bwd
-- name    : Formalism.L2.PairingIndexBounds.Rec.gh_read_bwd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:29:18.905239+00:00
-- url     : https://prove2.me/theorems/e47bf342-e06b-5c1b-a745-3555b7048f70
-- title:
--   Rec: gh read bwd
-- statement:
--   The Rec construction uses the gh read bwd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L126-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/BoundedHalfModels/AdicBoxOpenness/SqPowMulInvDivPowEqProdPow.lean#L126-L134

import Definitions.hex_5b.hex_fd.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_EqOffBound
import Definitions.hex_fc.hex_59.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_BoundedHalfModels_AdicBoxOpenness_SqPowMulInvDivPowEqProdPow
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open IsDedekindDomain
variable {R : Type} [CommRing R] [IsDedekindDomain R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
  {m n : Type}

theorem Formalism.L2.PairingIndexBounds.Rec.gh_read_bwd (I : Ideal R) {γ B : R} (v : HeightOneSpectrum R) (hγ0 : γ ≠ 0) (hγI : γ ∈ I)
    (hcopB : ∀ s : R, s ∉ v.asIdeal → IsCoprime s B) (Y : Submodule R (Matrix m n K)) {w : Matrix m n K}
    (hB : B • w ∈ I • Y) {s : R} (hs : s ∉ v.asIdeal) (h : s • ((algebraMap R K γ)⁻¹ • w) ∈ Y) :
    w ∈ I • Y := by sorry
