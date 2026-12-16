-- Prove2me | Theorems.hex_ff.hex_76.Thm_Formalism_MainNotions_G_KAat_latAt_eq_of_kerN
-- name    : Formalism.MainNotions.G.KAat.latAt_eq_of_kerN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:06:18.465798+00:00
-- url     : https://prove2.me/theorems/ff769141-3dcc-5220-86ca-b0896fcb1376
-- title:
--   KAat: lat At eq of ker N
-- statement:
--   The KAat construction uses the lat At eq of ker N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/KerLatRecTrivial.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartedClasses/KerLatRecTrivial.lean#L17-L25

import Definitions.hex_5d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_BasesAtSpec
import Definitions.hex_ad.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_KerLatRecTrivial
import Theorems.hex_fa.hex_82.Thm_Formalism_BasicNotions_D7_locSpan
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_a4.hex_45.Thm_Formalism_MainNotions_J_locSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.UG
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}

theorem Formalism.MainNotions.G.KAat.latAt_eq_of_kerN (fd : FData X D) (j : ℕ) (La Lb : X.Lt j) (v : X.Pl) (ρ : D.host.E →+* X.G.P.Qq v)
    (hk : fd.kerN j La = fd.kerN j Lb) (hf : fd.frM j La v = fd.frM j Lb v)
    (hWa : Formalism.L2.KerInert.RepTwLat.locSpan D (X.G.P.W v) ρ (fd.kerN j La) =
      (X.latAt v j La.2).map (((fd.frM j La v).mulVecLin).restrictScalars (X.G.P.W v)))
    (hWb : Formalism.L2.KerInert.RepTwLat.locSpan D (X.G.P.W v) ρ (fd.kerN j Lb) =
      (X.latAt v j Lb.2).map (((fd.frM j Lb v).mulVecLin).restrictScalars (X.G.P.W v)))
    (hM : Function.Injective (fd.frM j Lb v).mulVecLin) : X.latAt v j La.2 = X.latAt v j Lb.2 := by sorry
