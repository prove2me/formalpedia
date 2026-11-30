-- Prove2me | Theorems.hex_e9.hex_be.Thm_LateralTheory_E_H0Kernel_locSurj
-- name    : LateralTheory.E.H0Kernel.locSurj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:04:45.200801+00:00
-- url     : https://prove2.me/theorems/e9be1885-dfb2-5947-90ed-5459e1d519f1
-- title:
--   H0 Kernel: loc Surj
-- statement:
--   The H0 Kernel construction uses the loc Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BoundaryKernel.lean#L9-L13

import Definitions.hex_d1.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafShIsoOf
import Definitions.hex_92.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel_Formal
import Definitions.hex_f3.hex_4b.Def_Development_EtaleCohomology_EtaleSheaves_BoundaryKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.H0Kernel
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf

theorem LateralTheory.E.H0Kernel.locSurj (B : Scheme.{0}) (q : ℕ) {F G : SShv B q} (e : F ⟶ G) [Epi e] : Sheaf.IsLocallySurjective e := by sorry
