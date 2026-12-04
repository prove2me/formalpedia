-- Prove2me | Theorems.hex_ef.hex_dd.Thm_Formalism_MainNotions_TestSideCounting_OpCl_mono
-- name    : Formalism.MainNotions.TestSideCounting.OpCl_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T14:36:44.043309+00:00
-- url     : https://prove2.me/theorems/efdddb24-d674-5207-9bc4-6b4889e1be27
-- title:
--   Test Side Counting: Op Cl mono
-- statement:
--   The Test Side Counting construction uses the Op Cl mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/CloudBAtOfRho.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/CloudBAtOfRho.lean#L11-L16

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_88.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_DualInclusionLattices
import Definitions.hex_7a.hex_34.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MulMemRiemannRochSpaceAdd
import Definitions.hex_a5.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_CloudBAtOfRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.OpCl_mono {R : Type} [CommRing R] {n' k : ℕ} (TT : Finset (Fin n')) (c : ℕ)
    {M N : Submodule R (MvPolynomial (Fin n' × Fin k) R)} (h : M ≤ N) : OpCl TT c M ≤ OpCl TT c N := by sorry
