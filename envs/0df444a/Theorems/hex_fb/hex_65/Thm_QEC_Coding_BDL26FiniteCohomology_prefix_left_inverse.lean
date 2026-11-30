-- Prove2me | Theorems.hex_fb.hex_65.Thm_QEC_Coding_BDL26FiniteCohomology_prefix_left_inverse
-- name    : QEC.Coding.BDL26FiniteCohomology.prefix_left_inverse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T05:48:41.947282+00:00
-- url     : https://prove2.me/theorems/fb65d47b-4087-479c-831d-f8ece758e378
-- title:
--   BDL26 Finite Cohomology: prefix left inverse
-- statement:
--   The BDL26 Finite Cohomology construction uses the prefix left inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/FiniteCohomology.lean#L120-L121
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/FiniteCohomology.lean#L120-L121

import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_d8.hex_a0.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26FiniteCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical

theorem QEC.Coding.BDL26FiniteCohomology.prefix_left_inverse (S : OddScale) (n : Nat) (v : H1 S 0) :
    (prefixEquiv S n).symm (prefixEquiv S n v) = v := by sorry
