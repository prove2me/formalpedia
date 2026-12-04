-- Prove2me | Theorems.hex_f2.hex_e1.Thm_P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
-- name    : P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:45:38.22241+00:00
-- url     : https://prove2.me/theorems/f2e134fe-448c-52b6-931d-249b5ca32ed1
-- title:
--   P2 M Global Theory VB Sub cokernel   app eq zero iff d25d49db9efb: P2 M Global Theory VB Sub cokernel   app eq zero iff d25d49db9efb
-- statement:
--   The P2 M Global Theory VB Sub cokernel   app eq zero iff d25d49db9efb construction uses the P2 M Global Theory VB Sub cokernel   app eq zero iff d25d49db9efb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFrameOfForallExists.lean#L523-L526
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsFrameOfForallExists.lean#L523-L526

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_ad.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFrobGBaseChange
import Definitions.hex_3c.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFrameOfForallExists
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
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {ι : Type} [Fintype ι]
variable {r s : ℕ}
open GlobalTheory.VB.Sub
variable (N : Sub F)

theorem P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb {s : Γ(F, V)} :
    (cokernel.π N.incl).app V s = 0 ↔ s ∈ N.sec V := by sorry

alias «GlobalTheory».«VB».«Sub».«cokernel_π_app_eq_zero_iff» := P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb
