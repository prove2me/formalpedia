-- Prove2me | Theorems.hex_e8.hex_1f.Thm_SP4Compression_sphereMap_nullhomotopic_of_cellCompressible_all
-- name    : SP4Compression.sphereMap_nullhomotopic_of_cellCompressible_all
-- status  : Open
-- author  : @loader3229
-- created : 2026-12-12T11:47:21.857977+00:00
-- url     : https://prove2.me/theorems/e81f0632-48e8-5189-b9b6-b8e8dbd807a4
-- title:
--   Compressibility at every point makes every sphere map null-homotopic
-- statement:
--   Compressibility at every point implies every sphere map is null-homotopic. Assume that for every $y\in Y$ and every $n$, each generalized $n$-loop in $Y$ based at $y$ is homotopic relative to the cube boundary to the constant loop. Then for every $n$ and every continuous map $a:S^{n-1}\to Y$ there is a point $z\in Y$ such that $a$ is homotopic to the constant map at $z$.
--
--   For nonempty spheres one chooses a point $p$, takes $z=a(p)$, and uses compressibility at $z$; for $n=0$ the sphere is empty and the conclusion is trivial. The nontrivial ingredient is the identification of the cubical boundary model $I^m/\partial I^m$ with the sup-norm sphere. This cube/sphere quotient homeomorphism is absent from this Mathlib, so the statement is transplanted here.
-- source:
--   A. Hatcher, Algebraic Topology, Cambridge University Press (2002), §4.1 (compression criterion, cellular approximation, change of basepoint) and §4.2; Mathlib Topology/Homotopy/HomotopyGroup (GenLoop, HomotopyGroup.Pi, homotopyGroupEquivZerothHomotopyOfIsEmpty, pathConnectedSpace_iff_zerothHomotopy).

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001

set_option autoImplicit false

universe v

namespace SP4Compression

/-- Compressibility at every point makes every sphere map null-homotopic.

For a nonempty sphere choose a point `p`, take `z = a p`, and use compressibility at
`z`.  The cubical boundary model `I^m/∂I^m` must be identified with the sup-norm
sphere `S^{m-1}`; for `m = 0` the sphere is empty and the conclusion is trivial.
This cube/sphere quotient homeomorphism is absent from this Mathlib, so the
statement is transplanted here. -/
theorem sphereMap_nullhomotopic_of_cellCompressible_all (Y : Type v) [TopologicalSpace Y]
    (hall : ∀ y : Y, CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  sorry

end SP4Compression
