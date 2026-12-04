-- Prove2me | Theorems.hex_f2.hex_f7.Thm_VHC_kemeny_ccac_sigma2
-- name    : VHC.kemeny_ccac_sigma2
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:50:27.301842+00:00
-- url     : https://prove2.me/theorems/f2f74b41-d12f-50ee-8932-0ab3c04692d8
-- title:
--   Kemeny-CCAC is in $\Sigma_2^p$
-- statement:
--   The language of codes of yes-instances of Kemeny-CCAC is in $\Sigma_2^p$ (`BudgetCoreExchange.Sigma2P`, Cook's model). Guess the added candidates $D'$ and a ranking $r$ of $C \cup D'$ with $p$ on top. Then check in polynomial time that every ranking $r'$ of $C \cup D'$ has Kemeny score at least that of $r$.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Appendix, Proof of Theorem 6 (Kemeny-CCAC is Σ2p-complete); McGarvey 1953; Hemaspaandra–Spakowski–Vogel 2005, Lemmas 4.2 and 4.8

import Definitions.hex_dc.hex_7d.Def_VHC_Elections

namespace VHC

/-- Kemeny-CCAC is in Σᵖ₂. -/
theorem kemeny_ccac_sigma2 : langOf (CCAC KemenyWinner) ∈ BudgetCoreExchange.Sigma2P Sym := by
  sorry

end VHC
