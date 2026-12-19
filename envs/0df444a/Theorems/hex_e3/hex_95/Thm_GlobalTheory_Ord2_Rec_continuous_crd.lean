-- Prove2me | Theorems.hex_e3.hex_95.Thm_GlobalTheory_Ord2_Rec_continuous_crd
-- name    : GlobalTheory.Ord2.Rec.continuous_crd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:37:22.741651+00:00
-- url     : https://prove2.me/theorems/e39599b9-4171-56fa-a718-1ef06ab10c6a
-- title:
--   Rec: continuous crd
-- statement:
--   The Rec construction uses the continuous crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L194-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsQuotientMapToGSProd.lean#L194-L206

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_c9.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormLeOneOfIntegralInt
import Definitions.hex_9f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsQuotientMapToGSProd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f1.hex_91.Thm_LocMassOrdSF_continuous_crd
import Theorems.hex_fe.hex_49.Thm_PI_LevelKSplit_W_MVA_continuous_crd
import Theorems.hex_1c.hex_0a.Thm_PI_VolStabSW_PositiveNearLattice_continuous_crd
import Theorems.hex_f0.hex_94.Thm_PI_VolStabS_PositiveNearLattice_continuous_crd
import Theorems.hex_88.hex_16.Thm_PI_VolStabW_PositiveNearLattice_continuous_crd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.Rec
variable {l : ℕ} [Fact l.Prime] {c : Coef l}

theorem GlobalTheory.Ord2.Rec.continuous_crd {X : Type*} [TopologicalSpace X] {f : X → Qbar l} (hf : Continuous f)
    (hO : ∀ x, f x ∈ c.O) (n : ℕ) (i : Ix c) : Continuous fun x => crd c n i (f x) := by sorry
