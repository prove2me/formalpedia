-- Prove2me | Theorems.hex_fb.hex_af.Thm_DaviesMFHeis_rank_spectrum_zero_weight
-- name    : DaviesMFHeis.rank_spectrum_zero_weight
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-10T23:42:54.820955+00:00
-- url     : https://prove2.me/theorems/fbaf515e-0abf-54d7-8d3a-9e3e4d956e7d
-- title:
--   Every angular rank of the Heisenberg generator has its full spectrum at magnetic weight zero
-- statement:
--   For every angular rank, the local generator has the same set of eigenvalues on the entire rank as on its magnetic-weight-zero part. This includes empty sectors. Collective rotations commute with the local Davies generator, so every eigenvalue in an integer-spin representation has a weight-zero representative.
-- source:
--   Basso et al., https://arxiv.org/abs/2607.21798, Section 3.5 and Appendix F. Auxiliary lemma for Propositions 3.19 and 3.20.

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
open MFHeisGibbs

namespace DaviesMFHeis

theorem rank_spectrum_zero_weight (n l : ℕ) (β : ℝ) :
    eigsOn (Lloc β n) (Asec n l) = eigsOn (Lloc β n) (Asec2 n l 0) := by sorry

end DaviesMFHeis
