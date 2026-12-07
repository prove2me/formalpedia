-- Prove2me | Theorems.hex_ff.hex_54.Thm_P08A_HornProjectionClassification
-- name    : P08A_HornProjectionClassification
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T16:26:16.789115+00:00
-- url     : https://prove2.me/theorems/ff547cec-ce4e-574b-8c3d-f030b871b189
-- title:
--   Horn graph representability iff coordinatewise zero or conjunction
-- statement:
--   For every total Boolean function from n Boolean inputs to m Boolean outputs, its exact input-output graph is definable by existentially quantifying auxiliary variables from a Horn CNF if and only if each output coordinate is constantly false or is the conjunction of a subset of the input coordinates. The empty conjunction denotes true.
-- source:
--   P08-A research note on exact Horn-CNF existential projections of finite total Boolean-function graphs.

import Definitions.hex_f9.hex_4d.Def_P08A_HornProjectionClassifier

theorem P08A_HornProjectionClassification {n m : Nat} (f : (Fin n → Bool) → (Fin m → Bool)) : P08A.HornGraphRepresentable f ↔ P08A.VectorShape f := by sorry
