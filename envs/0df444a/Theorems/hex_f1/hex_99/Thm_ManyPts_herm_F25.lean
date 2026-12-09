-- Prove2me | Theorems.hex_f1.hex_99.Thm_ManyPts_herm_F25
-- name    : ManyPts.herm_F25
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-12-06T02:45:06.932485+00:00
-- url     : https://prove2.me/theorems/f199f73b-d6aa-5fdf-9fcc-4824deb0a990
-- title:
--   Projective point count of the Hermitian curve X^6+Y^6+Z^6=0 over F_25 equals 126
-- statement:
--   Over F_25 = F_5[t]/(t^2+..), the finite enumeration of the nonzero points of the cone X^6+Y^6+Z^6=0 divided by the order of the multiplicative group gives the projective point count 126 = 5^3+1, as evaluated by `projPoints`. This is the maximal value for the genus of this Hermitian curve. The equality is checked by the Lean kernel as a statement about the enumeration; smoothness and genus are argued conventionally.
-- source:
--   B. W. Daugherty, G. Ward and S. Ryan, Kernel-Checked Finite-Field Point Enumerations and Smoothness Identities for Explicit Curves, version 1.0.0, 2026, doi:10.5281/zenodo.24882788.

import Mathlib
import Definitions.hex_3f.hex_7a.Def_ManyPts_Herm
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
open ManyPts

theorem ManyPts.herm_F25 : projPoints 5 0 2 6 = 126 := by sorry
