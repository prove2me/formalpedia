-- Prove2me | Theorems.hex_ed.hex_96.Thm_MoranYanPAC_Main_private_pac_nearly_linear_lower
-- name    : MoranYanPAC.Main.private_pac_nearly_linear_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-04T05:58:48.69548+00:00
-- url     : https://prove2.me/theorems/ed96d352-d400-53a3-8693-00e09afa49f6
-- title:
--   Theorem 1 — nearly linear private PAC sample complexity (lower success probability)
-- statement:
--   There is a positive universal constant $C$ such that, for every arbitrary domain $X$ and every nonempty binary class $H\subseteq\{0,1\}^X$ with Littlestone dimension $d\ge1$, the following holds. For $0<\alpha,\beta,\delta<1$ and $0<\varepsilon\le1$, a randomized learner $A$ can be chosen, depending on $H,d$ and these parameters but not on the unknown distribution or target, which is $(\varepsilon,\delta)$-differentially private on all finite input lists.
--
--   For every labeled probability distribution $P$ realizable almost surely by one fixed $h^*\in H$, under the source's ordinary measurable-loss and uniform-event convention, and every integer sample size
--
--   $$n\ge\left\lceil C\frac{d\log(d/(\alpha\varepsilon\delta))+\log(1/\beta)}{\alpha\varepsilon}\right\rceil,$$
--
--   every hypothesis the selected learner can output has a measurable loss event, and
--
--   $$\Pr_{S\sim P^n,\,\hat h\sim A(S)}[L_P(\hat h)\le\alpha]\ge1-\beta.$$
--
--   The probability includes both sample and algorithm randomness. It is read as a lower probability: the lower Lebesgue integral, over the sample $S\sim P^n$, of the learner's conditional success probability $\Pr_{\hat h\sim A(S)}[L_P(\hat h)\le\alpha]$. If that conditional probability is a measurable function of the sample, this is the ordinary iterated probability; in general it is the supremum of the integrals of the measurable functions below it, so the bound is the conservative reading. Outputs may lie outside $H$. Privacy includes unrealizable and empty inputs and sizes below the accuracy threshold. No computational-efficiency or properness assertion is included. The universal constant comes before every instance and parameter. The printed logarithm is retained, including the entire endpoint parameter regime; it is not replaced by $\log(ed/(\alpha\varepsilon\delta))$.
--
--   **Formalization Note.** The VC-event convention is explicit for the source's local universe $U$. The selected learner's measurable output losses are a conclusion, not an assumption. Measurability of the conditional success probability as a function of the sample is **not** asserted. The source never discusses it, and for the source's learner it fails in some measurable spaces under the stated convention: the statement `MoranYanPAC.Learner.conditionalSuccess_aemeasurable` has a machine-checked disproof (a Vitali-set construction). The earlier form of this theorem, `MoranYanPAC.Main.private_pac_nearly_linear`, demanded that measurability as an extra conjunct and is therefore stronger than the source. Countably supported output laws suffice because the source construction has finite support on each input; no support restriction is imposed on $P$ or on $H$.
--
--   Differences from the source:
--   - encoding: probabilities of the source randomized rules → normalized PMF laws and nonnegative iterated probabilities; reason: the source construction has finite support on each input; distributions on examples remain arbitrary
--   - encoding: the ordinary implicit measurability convention for learning probabilities → explicit individual-loss, one-sample and two-sample event measurability as hypotheses; measurable loss events of the learner's outputs as a conclusion; reason: pins the events whose probabilities are used without assuming separability
--   - reading: the success probability $\Pr_{S,\hat h}[L_P(\hat h)\le\alpha]$ → the lower Lebesgue integral over the sample of the conditional success probability; reason: the source fixes no measurability of the learner in the sample, and the source's learner need not have it; the lower integral is the conservative value and equals the ordinary probability whenever the latter is defined
--   - encoding: an asymptotic O bound on integer sample complexity → a positive universal real constant followed by a natural ceiling threshold and accuracy at every larger integer; reason: this spells out the full uniform mathematical content of O with exact integer rounding
-- source:
--   Shay Moran, Chao Yan, STOC 2027 submission #772 (October 2026), Theorem 1, p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_c0.hex_37.Def_UnderstandingML_Online
import Definitions.hex_4a.hex_7d.Def_PrivLittlestone_localUniverse
import Definitions.hex_42.hex_68.Def_MoranYanPAC_Main_PACExperiment

set_option autoImplicit false

open MeasureTheory
namespace MoranYanPAC.Main

/-- Theorem 1, p. 3, with the success probability read as a lower probability. The constant
precedes every instance. The learner is chosen before the distribution and target, and is
private at every size. Every hypothesis the learner can output has a measurable loss event.
The success probability `pacSuccessProbability` is the lower Lebesgue integral over the sample
of the learner's conditional success probability; no measurability of the conditional success
in the sample is asserted, because the source learner does not have it in general measurable
spaces (`MoranYanPAC.Learner.conditionalSuccess_aemeasurable` is disproved). -/
theorem private_pac_nearly_linear_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MeasurableSpace X]
      (H : Set (X → Bool)) (d : ℕ), H.Nonempty →
      UnderstandingML.ldim H = d → 1 ≤ d →
      ∀ (α β ε δ : ℝ), 0 < α → α < 1 → 0 < β → β < 1 →
        0 < ε → ε ≤ 1 → 0 < δ → δ < 1 →
      ∃ A : List (X × Bool) → PMF (X → Bool), Private A ε δ ∧
        ∀ P : Measure (X × Bool), IsProbabilityMeasure P →
          VCEventsMeasurable (PrivLittlestone.localUniverse H d) P → Realizable H P →
          ∀ n : ℕ,
            ⌈C * ((d : ℝ) * Real.log ((d : ℝ) / (α * ε * δ)) +
              Real.log (1 / β)) / (α * ε)⌉₊ ≤ n →
            (∀ S : List (X × Bool), ∀ h ∈ (A S).support,
              MeasurableSet {z : X × Bool | h z.1 ≠ z.2}) ∧
            ENNReal.ofReal (1 - β) ≤ pacSuccessProbability A P α n := by sorry

end MoranYanPAC.Main
