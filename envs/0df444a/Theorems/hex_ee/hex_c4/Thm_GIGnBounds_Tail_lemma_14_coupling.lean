-- Prove2me | Theorems.hex_ee.hex_c4.Thm_GIGnBounds_Tail_lemma_14_coupling
-- name    : GIGnBounds.Tail.lemma_14_coupling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:04.715226+00:00
-- url     : https://prove2.me/theorems/eec471f3-a101-5769-919c-6c560817b43f
-- title:
--   Lemma 14, step 1: $\mathbb P(Q_{\mathrm{res}}(t)-m\ge x)\le\mathbb P(\sup_{s\le t}$ trailing-window arrivals minus completions $\ge x)$
-- statement:
--   **First half of Lemma 14: comparison with a system whose servers never idle.**
--
--   Let $m\ge1$. Let $A_e$ be an equilibrium renewal counting process whose inter-renewal times are distributed as $A$, and let $N_{e,1},\dots,N_{e,m}$ be equilibrium renewal counting processes whose inter-renewal times are distributed as $S$. All $m+1$ processes are independent. Assume $0<\mathbb E[A],\mathbb E[S]<\infty$. In an equilibrium renewal process the first renewal epoch is drawn from the equilibrium law $R(\cdot)$, and the later inter-renewal times are i.i.d. with the given law. Let $Q^{m}_{\mathrm{res}}(t)$ be the number in system at time $t$ in the FCFS GI/GI/$m$ queue $\mathcal Q^{m}_{\mathrm{res}}$. Its first arrival is distributed as $R(A)$, and all $m$ servers are busy at time $0$ with i.i.d. residual service times distributed as $R(S)$, independent of the arrivals.
--
--   Then for all $t,x>0$,
--
--   $$
--   \mathbb P\big(Q^{m}_{\mathrm{res}}(t)-m\ge x\big)\;\le\;\mathbb P\Big(\sup_{0\le s\le t}\Big[\big(A_e(t)-A_e(s)\big)-\sum_{i=1}^m\big(N_{e,i}(t)-N_{e,i}(s)\big)\Big]\ge x\Big).
--   $$
--
--   The right-hand side compares arrivals with potential service completions over the trailing window $(s,t]$. It comes from coupling the queue with a modified system in which every server works continuously on its own renewal sequence of service slots, so that idle time becomes wasted slots. Together with the time-reversal step (`GIGnBounds.Tail.lemma_14_reversal`), it gives Lemma 14.
--
--   **Formalization Note** The queue probability is taken under `queueMeasure m μA μS (resInit m μA μS)`. The renewal processes come from a `RenewalFamily` on an arbitrary probability space. The supremum is an `EReal` supremum over $s\in[0,t]$ (`supUpTo`).
-- source:
--   Li–Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, p. 36, Lemma 14, which is quoted from Gamarnik–Goldberg, Steady-state GI/GI/n queue in the Halfin–Whitt regime, Ann. Appl. Probab. 23(6) (2013) 2382–2419, arXiv:1103.1709 (comparison with the modified system in which servers are kept busy, followed by time reversal of the stationary renewal input)

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem lemma_14_coupling (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    (queueMeasure m μA μS (resInit m μA μS)).real {ω | x ≤ (queueLength ω t : ℝ) - m} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} := by sorry

end GIGnBounds.Tail
