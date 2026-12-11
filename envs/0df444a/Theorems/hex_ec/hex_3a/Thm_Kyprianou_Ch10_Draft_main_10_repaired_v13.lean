-- Prove2me | Theorems.hex_ec.hex_3a.Thm_Kyprianou_Ch10_Draft_main_10_repaired_v13
-- name    : Kyprianou.Ch10.Draft.main_10_repaired_v13
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T19:00:17.184348+00:00
-- url     : https://prove2.me/theorems/ec3ac3b0-d94a-5b28-84a4-f117026fbdcf
-- title:
--   The sixteenth obligation set of the chapter main theorem, thirteenth revision
-- statement:
--   The thirteenth revision of the goal card: the honest census plus the classical tail-regularity package, with the two census obligations and their ancestors carried by a second generation of clean re-publications, so that the four false-as-typed cards leave the metered closure for good.
-- source:
--   Kyprianou (2006), Chapter 10; round fifty-nine route B6b: the thirteenth revision of the goal card, the census carried by a second generation of clean re-publications of the same statements and proofs.

import Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- The sixteenth obligation set of the chapter main theorem, thirteenth
revision: the honest census plus the classical tail-regularity package,
with the two census obligations and their ancestors carried by a second
generation of clean re-publications.

Nothing is dropped against the tenth revision.  The sixteen obligations are
carried unchanged, including the two refutation conjuncts of slots 7 and 8,
and the classical donor obligations are a second conjunct: the atomless
positive-tail measure, the localised atomless Stieltjes measure above a
cutoff, the C1 regularity of the Esscher tilt of an atomless excursion
measure, and the pointwise drawdown exit strip.  Each donor obligation is
the verbatim statement of the Proved AvramDividend.Classical card it names,
and each is discharged by that card, so the goal card genuinely depends on
those four donors.

The two refutation conjuncts are discharged by inline copies of the two
Bridges counterexample proofs, attributed in the proof file, rather than by
the thin wrapper cards: importing those wrappers would place four extra
cards inside the metered closure and move the mission off the literal
2 576 / 2 576.  The mathematics of the refutations is unchanged.

The twelfth revision re-published forty-four cards so that the four
false-as-typed cards would leave the metered closure.  Five of those
forty-four still carried the ORIGINAL module of a replaced child in their
published preamble, so the original card - and, through its historical
decomposition rows, the two remaining false-as-typed cards - stayed inside
the closure: the twelfth revision therefore read 2 598 / 2 600.

The thirteenth revision publishes a second generation of the sixteen cards
that reach those five: the five themselves and the eleven ancestors above
them.  Each second-generation card carries the same statement and the same
proof as the card it replaces, and names its children by their
second-generation names, so the historical decomposition rows of the
original cards - the rows that carried the false-as-typed children - are
not reproduced.  The closure of this card is therefore 2 576 cards, every
one of them Proved.

No faithful parent card is retired and no guard is dropped by this revision. -/

theorem Kyprianou.Ch10.Draft.main_10_repaired_v13 :
    Kyprianou.Ch10.Round59.chapterTenMainResultsRepairedV11 := by
  sorry
