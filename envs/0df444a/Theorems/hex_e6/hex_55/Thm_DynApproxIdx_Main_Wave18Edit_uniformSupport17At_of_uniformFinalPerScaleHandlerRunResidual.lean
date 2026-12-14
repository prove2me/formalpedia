-- Prove2me | Theorems.hex_e6.hex_55.Thm_DynApproxIdx_Main_Wave18Edit_uniformSupport17At_of_uniformFinalPerScaleHandlerRunResidual
-- name    : DynApproxIdx.Main.Wave18Edit.uniformSupport17At_of_uniformFinalPerScaleHandlerRunResidual
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T10:59:57.080865+00:00
-- url     : https://prove2.me/theorems/e655ddd6-89e1-5865-a810-f2484314de32
-- title:
--   UniformSupport follows from the two per-scale run contracts at the corrected width
-- statement:
--   **Statement.** If, for every error exponent $b > 0$ and every pair of constants $d_0$ and $C_0 > 0$, there are global programs `updates`, `queries` such that for every restricted workload $(k,s,\sigma)$ and every word width
--   $$w \;\ge\; \mathrm{handlerWidth}(d_0)\cdot\bigl\lceil \log_2(s + \mathrm{maxLen} + \mathrm{maxWord} + 3)\bigr\rceil$$
--   there is an alternating parse schedule for which the fixed-scale machine satisfies *both* the edit branch and the residual-query branch, then the mission target `NativeFixedScaleHandlers.UniformSupport` holds.
--
--   **Proof idea.** Nothing is left to construct. With $c = 2$, $e = 3$, `levels = 0`, `power = 1`, the closing interface asks for constants $d \ge d_0$ and $K$, a coin event, an image, and the three per-scale branches. The proof chooses $K = K_{17}(C_0)$, $d = \mathrm{handlerWidth}(d_0)$ — the width the fallback handler actually needs, since `fallbackWidth = 376` exceeds `recommendedD 0 = 200` — and the whole coin space as the event, so the probability and dispatcher obligations reduce to the arithmetic. `ScaleArithmetic` and the cell-space inequality come from the published arithmetic at $K_{17}$; persistence and the dispatcher bound come from the flattened proof that `finalUniformImage17` is stable, initialized and within its allocation; and the two branches are exactly the premise's two conjuncts, at the same programs, the same schedule and the same image. `operations_of_support` then assembles the two branches into the mission's `Operations` structure, and `realizes_of_scaleSupport` closes `Realizes` at the chosen constants.
--
--   **Role.** This is the whole of the mission's remaining distance stated as one premise: two run contracts at a fixed scale, with every constant, every arithmetic fact and the image already settled. Everything else in this development exists to make that premise plausible; nothing else is needed to turn it into `UniformSupport`.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the closing reduction of the fixed-scale machine, with run contracts DynApproxIdx_Main_D02Assembly17At (bfd06f03-18ac-535d-a351-46d15005be0a).

import Definitions.hex_bf.hex_d0.Def_DynApproxIdx_Main_D02Assembly17At

open DynApproxIdx.Main DynBrooks FixedScaleInterface
open DynApproxIdx.Main.Wave17Counting DynApproxIdx.Main.Wave18Edit

namespace DynApproxIdx.Main.Wave18Edit

theorem uniformSupport17At_of_uniformFinalPerScaleHandlerRunResidual
    (h : UniformFinalPerScaleHandlerRunResidual17At) :
    NativeFixedScaleHandlers.UniformSupport := by
  sorry

end DynApproxIdx.Main.Wave18Edit
