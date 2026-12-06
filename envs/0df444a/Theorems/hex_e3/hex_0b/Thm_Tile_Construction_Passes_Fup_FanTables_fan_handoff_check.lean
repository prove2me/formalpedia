-- Prove2me | Theorems.hex_e3.hex_0b.Thm_Tile_Construction_Passes_Fup_FanTables_fan_handoff_check
-- name    : Tile.Construction.Passes.Fup.FanTables.fan_handoff_check
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:46:29.274864+00:00
-- url     : https://prove2.me/theorems/e30b7a63-b45b-42a4-bcbc-bbaf06c60124
-- title:
--   Lemma fan_handoff_check (Passes.Fup.FanTables)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fup.FanTables.fan_handoff_check` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fup.FanTables`). Source docstring: **`FUP.9`'s head followed by FAN's launch passes the route check.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/FanTables.lean#L210

import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp
import Definitions.hex_c7.hex_11.Def_Tile_Construction_Passes_Fup_FanTables
import Definitions.hex_0b.hex_27.Def_Tile_Construction_Passes_Fup_G4Faces
import Definitions.hex_1c.hex_a0.Def_Tile_Construction_Passes_Fup_TemplateTables
import Definitions.hex_aa.hex_e6.Def_Tile_Construction_Passes_Fup_TypedRows
import Aesop.Search.Queue
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.FanTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.TemplateTables (Pl ent par headP lastStepT stepPart handoffB)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 codeG bucketG)

open Tile.Construction.Passes.Fup.G4Faces (recvG)

open Tile.Construction.Passes.Fup.G4Rows (luLab)

open Tile.Construction.Passes.Fup.G4Codec (enc0)

open Tile.Construction.Passes.Fup.TypedRows (launchIdx)

open Tile.Construction.Passes.Fup.TypedTables (rowOf)

open Tile.Construction.Passes.Fup.G4Codec (parityBit)

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Checker.FiniteSingletonTrace (directions indexBucket)

theorem fan_handoff_check (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]
      (headTable (8 : Fin 9) p ++ [fanLU p]) = true := by sorry

end FanTables

end Fup

end Passes

end Construction

end Tile
