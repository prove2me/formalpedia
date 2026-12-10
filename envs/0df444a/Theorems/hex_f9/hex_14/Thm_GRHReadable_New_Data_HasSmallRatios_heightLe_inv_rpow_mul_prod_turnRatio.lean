-- Prove2me | Theorems.hex_f9.hex_14.Thm_GRHReadable_New_Data_HasSmallRatios_heightLe_inv_rpow_mul_prod_turnRatio
-- name    : GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-12-10T01:11:20.600975+00:00
-- url     : https://prove2.me/theorems/f914c788-6dbc-5af4-885d-2a63ecc27659
-- title:
--   GRHReadable.New.Data.HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio: intermediate lemma of the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)
-- statement:
--   An intermediate lemma of the split of the formal proof of `mathlib_riemannHypothesis`, carved for this platform from the Lean development *the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src)* by Anthropic ([github.com/lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207) at commit 72fead1; this split is carved from a port of it: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable). The statement and its proof are that development's. It formalizes Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf). It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `GRHReadable.Finset.GRHReadable.Matrix.GRHReadable.New.LevelPlaces.LevelForm.GRHReadable.New.Data`, with `open GRHReadable`, `open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap`):
--
--   ```lean
--   lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
--       (hθ : D.HasSmallRatios θ) (e : ℤ) :
--       HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
--         ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
--           ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹
--   ```
--
--   **Definitions.** The statement is written with `GRHReadable.New.Parameters` (definitions bundle `GRHReadableT010` of this split); `GRHReadable.New.PrimePadicIso` (definitions bundle `GRHReadableT094` of this split); `GRHReadable.New.HeightLe` (definitions bundle `GRHReadableT110` of this split); `GRHReadable.New.Data` and `GRHReadable.New.Data.t` (definitions bundle `GRHReadableT126` of this split); `GRHReadable.New.Data.x₁`, `GRHReadable.New.Data.TameChar.normQ` and `GRHReadable.New.Data.Twist` (definitions bundle `GRHReadableT144` of this split); `GRHReadable.New.Data.MFoldTwist` (definitions bundle `GRHReadableT158` of this split); `GRHReadable.New.Data.HasSmallRatios` (definitions bundle `GRHReadableT168` of this split); `GRHReadable.New.Data.turnRatio` (definitions bundle `GRHReadableT175` of this split).
--
--   **Used by.** The proof of `GRHReadable.New.Data.integral_forms_long` of this split imports it.
-- source:
--   Anthropic, the readable edition of the Lean proof of GRH for Dirichlet L-functions (folder grh/src), https://github.com/lsernau/grh-lean (commit 72fead1); ported: to Lean 4.33.1 and Mathlib 0df444a3, every declaration moved under the namespace GRHReadable; after Levent Alpöge's proof, with Claude (https://alpo.ge/remark.pdf); Apache-2.0

import Mathlib
import Definitions.hex_8a.hex_99.Def_GRHReadableT168
import Definitions.hex_b8.hex_29.Def_GRHReadableT175

section

namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.Matrix end GRHReadable.Matrix
namespace GRHReadable.New.LevelPlaces.LevelForm end GRHReadable.New.LevelPlaces.LevelForm
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable

namespace New.Data

open _root_.Submodule _root_.Module _root_.Real _root_.GRHReadable.Finset _root_.Finset _root_.GRHReadable.Matrix _root_.Matrix _root_.GRHReadable.New.LevelPlaces.LevelForm _root_.LinearMap

variable {P : Parameters} {D : Data P}

lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_turnRatio {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (D.m * D.m * (D.t * D.x₁)) fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Finset.range D.m, ∏ j ∈ Finset.range D.m, D.turnRatio i j (θ ι) : ℝ) : ℂ)⁻¹ := by
  sorry

end New.Data
end GRHReadable
end
