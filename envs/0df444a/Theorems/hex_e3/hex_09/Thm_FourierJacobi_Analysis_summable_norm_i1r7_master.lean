-- Prove2me | Theorems.hex_e3.hex_09.Thm_FourierJacobi_Analysis_summable_norm_i1r7_master
-- name    : FourierJacobi.Analysis.summable_norm_i1r7_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:07:42.880853+00:00
-- url     : https://prove2.me/theorems/e309b9c5-3d9e-4a4c-a876-df48e562a2fd
-- title:
--   Analysis: summable norm i1r7 master
-- statement:
--   The Analysis construction uses the summable norm i1r7 master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L623-L632
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L623-L632

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem FourierJacobi.Analysis.summable_norm_i1r7_master (q t d U V T : ℂ)
    (ht : t ≠ 0) (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    Summable (fun p : I1Cell 10 => ‖masterTerm q t d U V T 1 p.val‖) := by sorry
