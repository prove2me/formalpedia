-- Prove2me | Definitions.hex_c2.hex_eb.Def_CapacityGap_BellReadout
-- name    : CapacityGap_BellReadout
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:54:43.621096+00:00
-- url     : https://prove2.me/theorems/c2ebd222-ded1-5294-9be4-ec6003eb2b72
-- title:
--   Holevo information of flagged additive Bell readouts
-- statement:
--   In a common readout basis, the flag and displaced Bell label form a classical
--   pair. The proof takes the entropy of the actual output density matrices and
--   constructs the uniform input ensemble in the supremum defining Holevo information.
--   All logarithms in this module are natural.
--
--   The product list of possible difference displacements at the reported flag. Retained sites use the reported list, and the remaining coordinates are uniform. Bernoulli mask law for a single block.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/BellReadout.lean

import Definitions.hex_b6.hex_03.Def_CapacityGap_Bell
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_01.hex_c3.Def_Nonadditivity_BellOutput
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_96.hex_68.Def_Nonadditivity_PureChannelEntropy
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/

noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles











variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise


section Masks

variable {m p h : ℕ} [NeZero p]

/-- The product list of possible difference displacements at the reported flag.
Retained sites use the reported list, and the remaining coordinates are uniform. -/
def noiseSupport (H : Fin m → Finset (ZMod p)) (b : Fin m → Bool) : Finset (Fin m → ZMod p) :=
  Fintype.piFinset (fun i => if b i then H i else Finset.univ)

/-- Bernoulli mask law for a single block. -/
def maskMass (retention : ℝ) (b : Fin m → Bool) : ℝ :=
  ∏ i, if b i then retention else 1 - retention





end Masks

end Nonadditivity.BellReadout


