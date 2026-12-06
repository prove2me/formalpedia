-- Prove2me | Theorems.hex_fc.hex_28.Thm_Tile_Construction_Native_ExecutableCompiler_thm_1_3_computable
-- name    : Tile.Construction.Native.ExecutableCompiler.thm_1_3_computable
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T01:59:35.370227+00:00
-- url     : https://prove2.me/theorems/fc289f79-3d84-46cf-8249-82d94fe6d76a
-- title:
--   Theorem 1.3 (corrected, computable form): executable compiler and pointwise universality
-- statement:
--   For the fixed three-dimensional tile platform $U$ = `Tile.Construction.Platform.Platform.platform` with its tile index, there is a total computable function from codes of two-dimensional target systems to program data consisting of a scale, a finite seed of $U$, and a decoder. For every valid temperature-$1$ code, the emitted program is valid and $U$ with its seed and decoder simulates the decoded target at temperature $1$ in the sense of Definition 2.4. Separately, $U$ is pointwise intrinsically universal at temperature $1$ for the two-dimensional aTAM systems at temperature $1$ with finite seeds in any glue-label universe. The simulator gives every string glue strength one. The clean-mapping condition allows all occupied sites to lie in the origin block even if that block decodes to no tile. The statement is the corrected Theorem 1.3 of the formalization's errata: (i) the target class is the two-dimensional aTAM systems at temperature $1$ (as printed, the class of all 2D systems contains the temperature-2 system of Theorem 1.6, which no 3D temperature-1 system simulates); (ii) every finite seed is allowed (Section 4 treats single-tile seeds); (iii) a 2D target is read in the plane $z=0$ of the 3D block grid and clean mapping is required in the 3D block grid, the stronger of the two readings of §2.3.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40); intrinsic universality with computable representation and seed maps, pp. 11-12. Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean#L243

import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp
import Definitions.hex_40.hex_cb.Def_Tile_Construction_Encoding_GridLayout
import Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.SimpLemmas
import Init.System.IOError
import Init.System.ST
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.Simulation

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem thm_1_3_computable :
    Nonempty (ExecutableCompiler Tile.Construction.Platform.Platform.platform
        Tile.Construction.Platform.Platform.tileIndex 1 Nat.one_pos
      Tile.Construction.Encoding.GridLayout.slice (fun code => code.temperature = 1)) ∧
    PointwiseUniversalAt Tile.Construction.Platform.Platform.platform 1
        Tile.Construction.Encoding.GridLayout.slice
      (FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by sorry

end

end ExecutableCompiler

end Native

end Construction

end Tile
