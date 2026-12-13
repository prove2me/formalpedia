-- Prove2me | Theorems.hex_ea.hex_cd.Thm_MindUploadingTheory_mut22_known_weight_needs_three_readouts
-- name    : MindUploadingTheory.mut22_known_weight_needs_three_readouts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:26:25.023117+00:00
-- url     : https://prove2.me/theorems/eacd3278-4154-556d-987a-633ecccc3160
-- title:
--   B05-L2: known weight reduces the identification experiment
-- statement:
--   When the positive weight is already known, the original first response, one fully reset first response and one reset paired-pulse response at a fixed positive interval determine the release fraction, recovery time and initial resource uniquely.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, first edition (2026-11-30), explicitly specified mathematical extension (2026-12-02). https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU Source B05, including B05-L1/L2. The depletion-only event model is fixed explicitly; the exact recovery formula and continuous-measurement lower bound are derived exercises, not attributed to the original physiological experiment.

import Definitions.hex_5d.hex_e6.Def_MUT_ShortTermSynapse
open scoped BigOperators
open Set Filter

namespace MindUploadingTheory

theorem mut22_known_weight_needs_three_readouts (p q : MUT_STPParameter) (hp : MUT_STPValid p) (hq : MUT_STPValid q)
    (hw : 0 < p.weight) (hU : 0 < p.release) (hUq : 0 < q.release)
    (hweight : p.weight = q.weight) (d : ℝ) (hd : 0 < d) :
    MUT_STPKnownWeightReadout p d = MUT_STPKnownWeightReadout q d ↔ p = q := by sorry

end MindUploadingTheory
