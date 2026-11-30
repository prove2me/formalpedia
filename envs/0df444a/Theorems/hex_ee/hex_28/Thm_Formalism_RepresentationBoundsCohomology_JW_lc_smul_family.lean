-- Prove2me | Theorems.hex_ee.hex_28.Thm_Formalism_RepresentationBoundsCohomology_JW_lc_smul_family
-- name    : Formalism.RepresentationBoundsCohomology.JW.lc_smul_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:05:22.585681+00:00
-- url     : https://prove2.me/theorems/ee28baba-1b8c-433e-b98b-d35b946fc195
-- title:
--   JW: lc smul family
-- statement:
--   The JW construction uses the lc smul family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/DenseTopActions/DenseTopActionProofs/OneAddPowSubOne.lean#L79-L82

import Definitions.hex_8c.hex_0d.Def_Formalism_WachLatticeTwists_DenseTopActions_Statement
import Definitions.hex_51.hex_7d.Def_Formalism_WachLatticeTwists_DenseTopActions_DenseTopActionProofs_OneAddPowSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JW
open Matrix Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
variable {A : Type} [CommRing A] {ι : Type} {D : Type} [AddCommGroup D] [Module A D]
  {As : Type} [CommRing As]

theorem Formalism.RepresentationBoundsCohomology.JW.lc_smul_family (jS : As →+* (ι → A)) {r : ℕ} (b : Fin r → ι → D) (v : Fin r → As)
    (a : ι → A) : lc jS (fun l => a • b l) v = a • lc jS b v := by sorry
