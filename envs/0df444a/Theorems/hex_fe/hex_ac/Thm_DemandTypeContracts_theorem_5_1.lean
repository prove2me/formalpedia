-- Prove2me | Theorems.hex_fe.hex_ac.Thm_DemandTypeContracts_theorem_5_1
-- name    : DemandTypeContracts.theorem_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:23.780596+00:00
-- url     : https://prove2.me/theorems/feaca088-9bbc-572d-88cd-a5c80d063da6
-- title:
--   Theorem 5.1 — demand queries for succinct demand types
-- statement:
--   Every succinct demand-type family has one uniform program of the unit-cost real-RAM with a value oracle which, for every n, every f in the family and every real price vector, halts within a polynomial in n number of steps (each value query and each arithmetic, comparison or control step costs one) with a demanded bundle.
--
--   Differences from the source:
--   - encoding: polynomial-time algorithm with value-oracle access (machine model unspecified) → one uniform program of an explicit unit-cost real-RAM with a value oracle (Instr, Program.run), counting every executed instruction including queries; reason: the paper leaves the machine model implicit; the real-RAM is the standard model for real-valued inputs and changes no instance
--   - generalization: a succinct demand-type family (exact within the paper's monotone set functions) → a family with an exact cover family over all nonnegative set functions or over the monotone ones; reason: each reading of exactness gives f ∈ Ctype(V_n) for f ∈ C, which is all the algorithm needs; it specializes to the source claim
-- source:
--   arXiv:2604.15125v1, Theorem 5.1, p. 17

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem 5.1, p. 17: one uniform program answers demand queries for a
succinct demand-type family in polynomially many steps of the unit-cost real-RAM with a value
oracle. -/
theorem theorem_5_1 :
    ∀ (C : ClassFamily) (V : CoverFamily), IsSuccinct C V →
      ∃ P : Program, IsPolyTimeDemandAlgorithm C P := by sorry

end DemandTypeContracts
