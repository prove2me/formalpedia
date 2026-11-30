-- Prove2me | Theorems.hex_ea.hex_07.Thm_FourBlockIP350_Main_IDP_idpPeriod_computable
-- name    : FourBlockIP350.Main.IDP.idpPeriod_computable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:08.221473+00:00
-- url     : https://prove2.me/theorems/ea07604f-c6a0-569a-be56-5db2444a2ade
-- title:
--   The IDP dilation factor $N(k,\bar\Delta)$ is computable
-- statement:
--   The explicit IDP dilation factor $N(k,\bar\Delta)=$ `idpPeriod k Δ` is a total computable function of the pair $(k,\bar\Delta)$: there is a single deterministic multitape Turing machine which, on input the self-delimiting binary encodings of $k$ and $\bar\Delta$ (concatenated), halts with the self-delimiting binary encoding of $N(k,\bar\Delta)$ on its output tape.
--
--   Together with the explicit dilation property, this gives the computable positive integer $N$ claimed in Proposition 2.6.
--
--   **Formalization Note** Computability is witnessed by an `IntMul.MultitapeTM` through `ComputablePairFunction`; no running-time bound is required.
-- source:
--   Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 submission #350), Proposition 2.6, p. 5 (citing Ligthart 2026, Corollary 12)

import Mathlib
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding
import Definitions.hex_7c.hex_f5.Def_FourBlockIP350_Main_IDPPeriod

namespace FourBlockIP350.Main.IDP

theorem idpPeriod_computable : ComputablePairFunction idpPeriod := by sorry

end FourBlockIP350.Main.IDP
