-- Prove2me | Theorems.hex_e7.hex_4f.Thm_GlobalTheory_VB_IsSplitBy_isFiniteQC_eigen
-- name    : GlobalTheory.VB.IsSplitBy.isFiniteQC_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T08:36:55.132793+00:00
-- url     : https://prove2.me/theorems/e74fdd32-dae7-5d2a-b21f-d624fb42eaff
-- title:
--   Is Split By: is Finite QC eigen
-- statement:
--   The Is Split By construction uses the is Finite QC eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L357-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsQuasicoherentEigenQuot.lean#L357-L360

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
variable {O : Type} [CommRing O] {k : Type} [Field k] {ι : Type}
variable {σ : ι → (O →+* k)}
variable [Algebra k Γ(X, ⊤)] (ρ : O →+* End F)
open GlobalTheory.VB.IsSplitBy
variable [DecidableEq ι] (h : IsSplitBy σ)
variable [Fintype ι]
omit [DecidableEq ι] [Fintype ι]
include h

theorem GlobalTheory.VB.IsSplitBy.isFiniteQC_eigen [IsFiniteQC F] (j : ι) : IsFiniteQC (eigen ρ (scal X (σ j))) := by sorry
