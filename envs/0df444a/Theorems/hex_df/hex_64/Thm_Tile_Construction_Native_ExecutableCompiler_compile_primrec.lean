-- Prove2me | Theorems.hex_df.hex_64.Thm_Tile_Construction_Native_ExecutableCompiler_compile_primrec
-- name    : Tile.Construction.Native.ExecutableCompiler.compile_primrec
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T07:35:37.848838+00:00
-- url     : https://prove2.me/theorems/df6434ae-0774-5825-ab7a-cb798c224bac
-- title:
--   The compiler of Theorem 1.3 is primitive recursive
-- statement:
--   The function `compile` sending a canonical code of a two-dimensional target system to the program data of the fixed platform (scale, programmed seed, envelope and acceptance test) is primitive recursive; in particular it is computable.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40) (computability of the seed map). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/ExecutableCompiler.lean#L110

import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.ExecutableCompiler

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Simulation.CanonicalSingletonRoot

open Tile.Simulation.SeedListReplay Tile.Simulation.SeedListSearch

open Tile.Simulation.BlockEnvelope

open Tile.Construction.Native.ProgramSerialization (decoderRows)

open Tile.Construction.Native.SeedRaw (nativeSeedRaw)

open Tile.Construction.Native.SingletonCompiler (compileSingleton)

universe u

noncomputable section

attribute [local irreducible] Tile.Construction.Model.Scale.widths
    Tile.Construction.Model.Scale.pitch Tile.Construction.Platform.Platform.tileIndex
  Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem compile_primrec : Primrec compile := by sorry

end

end ExecutableCompiler

end Native

end Construction

end Tile
