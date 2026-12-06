-- Prove2me | Theorems.hex_f8.hex_5a.Thm_Tile_Construction_Native_ExecutableCompiler_theorem_1_3_computable_exists
-- name    : Tile.Construction.Native.ExecutableCompiler.theorem_1_3_computable_exists
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-28T15:30:36.991587+00:00
-- url     : https://prove2.me/theorems/f85a2762-9d09-5b55-bec8-4606d7b46906
-- title:
--   Theorem 1.3 (corrected, computable form): a 3D tile set with an executable compiler
-- statement:
--   There are a three-dimensional tile platform $U$ and a tile index of $U$ such that (a) there is a total computable function from codes of two-dimensional target systems to program data consisting of a scale, a finite seed of $U$ and a decoder, valid and correct for every code of a temperature-$1$ system, so that $U$ with the emitted seed and decoder simulates the decoded target at temperature $1$ in the sense of Definition 2.4; and (b) $U$ is pointwise intrinsically universal at temperature $1$ for the two-dimensional aTAM systems at temperature $1$ with finite seeds in any glue-label universe. The statement is the corrected Theorem 1.3 of the formalization's errata: (i) the target class is the two-dimensional aTAM systems at temperature $1$ (as printed, the class of all 2D systems contains the temperature-2 system of Theorem 1.6, which no 3D temperature-1 system simulates); (ii) every finite seed is allowed (Section 4 treats single-tile seeds); (iii) a 2D target is read in the plane $z=0$ of the 3D block grid, with clean mapping required in the 3D block grid, the stronger of the two readings of Section 2.3.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), Theorem 1.3 (p. 4; SODA p. 754) and its proof in Section 4 (pp. 22-40); definitions: Definitions 2.1-2.4 and intrinsic universality, pp. 11-12.

import Definitions.hex_e9.hex_62.Def_Tile_Simulation_ExecutableCompiler
import Definitions.hex_a1.hex_2e.Def_Tile_Simulation_IntrinsicUniversality
import Definitions.hex_76.hex_f7.Def_Tile_Blocks_Embedding
import Definitions.hex_9b.hex_ca.Def_Tile_Construction_Native_ExecutableCompiler_grp
import Definitions.hex_07.hex_19.Def_Tile_Simulation_IntrinsicUniversality_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

theorem Tile.Construction.Native.ExecutableCompiler.theorem_1_3_computable_exists :
    ∃ (U : Tile.Simulation.TilePlatform 3 String) (index : Tile.Simulation.PlatformTileIndex U),
      Nonempty (Tile.Simulation.ExecutableCompiler U index 1 Nat.one_pos
          Tile.Blocks.SliceEmbedding.plane2In3 (fun code => code.temperature = 1)) ∧
      Tile.Simulation.PointwiseUniversalAt U 1 Tile.Blocks.SliceEmbedding.plane2In3
        (Tile.Simulation.FiniteSeedTemperatureOneATAM.{u} (d := 2)) := by sorry
