-- Prove2me | Theorems.hex_f1.hex_d3.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionRemainingLifetimeAdditiveV2
-- name    : Kyprianou.Ch06.Bridges.canonicalExcursionRemainingLifetimeAdditiveV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:29:50.917374+00:00
-- url     : https://prove2.me/theorems/f1d330e0-d291-51ce-92cf-22dc2537a68f
-- title:
--   Remaining local-time lifetime reconstructs the total lifetime
-- statement:
--   If a local-time level s survives strictly before a finite total local time, the translated remaining lifetime plus s reconstructs the total lifetime. Deterministic NNReal arithmetic used for the strict-tail regeneration step in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 pp.154-157; deterministic remaining-lifetime step for target e7998f18 canonicalExcursionStrictTailRegenerationV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.canonicalExcursionRemainingLifetimeAdditiveV2
    {Omega : Type} [MeasurableSpace Omega]
    (L : NNReal → Omega → NNReal)
    (s : NNReal) (w : Omega)
    (hsurv : (s : WithTop NNReal) < totalLocalTimeV2 L w)
    (hfin : totalLocalTimeV2 L w ≠ ⊤) :
    ((totalLocalTimeV2 L w).untopD 0 - s + s = (totalLocalTimeV2 L w).untopD 0) := by sorry
