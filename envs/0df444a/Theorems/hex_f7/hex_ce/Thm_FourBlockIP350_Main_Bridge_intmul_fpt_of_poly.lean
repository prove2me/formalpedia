-- Prove2me | Theorems.hex_f7.hex_ce.Thm_FourBlockIP350_Main_Bridge_intmul_fpt_of_poly
-- name    : FourBlockIP350.Main.Bridge.intmul_fpt_of_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:19.827285+00:00
-- url     : https://prove2.me/theorems/f7ce945f-b3c8-5517-a27a-3a34fd08a42b
-- title:
--   FPT multitape machines from polynomial-time programs on padded inputs
-- statement:
--   Let $e_a:\alpha\to\{0,1\}^*$ encode the instances of a problem and let $\kappa:\alpha\to\mathbb N$ be a parameter. Suppose that
--
--   1. the parameter can be read off the encoding in polynomial time: there is a polynomial-time function $k_f$ (in the sense of the `Automatic.Poly` calculus of the Boolean stack-machine library) with $k_f(e_a(a))=\kappa(a)$;
--   2. a polynomial-time function $f$ on pairs (word, unary padding) satisfies $f\bigl(e_a(a),\,1^{2^{\kappa(a)}}\bigr)=\mathrm{out}(a)$ for every instance $a$.
--
--   Then there are one constant $C$ and one deterministic multitape Turing machine $P$ such that, for every instance $a$, $P$ started on $e_a(a)$ halts with output exactly $\mathrm{out}(a)$ within
--
--   $$C\cdot 2^{C\kappa(a)}\cdot(|e_a(a)|+1)^{C}$$
--
--   steps.
--
--   This is the form in which fixed-parameter running times $f(k,\bar\Delta)\,|I|^{O(1)}$ are established: the algorithm is written as a polynomial-time program that may use $2^{\kappa}$ units of padding, for a parameter $\kappa$ depending only on $k$ and $\bar\Delta$.
-- source:
--   Model: A. Montanaro, Computational Complexity lecture notes (Cambridge 2012), §3.4 multitape Turing machines (the IntMul.MultitapeTM model of this mission); simulated model: Boolean multi-stack machines (Mathlib Turing.TM2 with Bool stacks) of the OpenAI polynomial-time library (Definitions.Def_QuantumMaxCutFiniteNumericRuntime). Needed for the running-time statements of Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 #350), Theorem 1.1, Theorem 2.8, Lemma 3.2, Lemma 5.1, Theorem 5.2.

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding

namespace FourBlockIP350.Main.Bridge

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

theorem intmul_fpt_of_poly {α : Type} (ea : α → List Bool) (κ : α → ℕ) (out : α → List Bool)
    (kf : List Bool → ℕ) (hk : Automatic.Poly kf) (hkf : ∀ a, kf (ea a) = κ a)
    (f : List Bool × List Unit → List Bool) (hf : Automatic.Poly f)
    (hfa : ∀ a, f (ea a, List.replicate (2 ^ κ a) ()) = out a) :
    ∃ C : ℕ, ∃ P : IntMul.MultitapeTM, ∀ a,
      ComputesWithin P (ea a) (out a) (C * 2 ^ (C * κ a) * ((ea a).length + 1) ^ C) := by sorry

end FourBlockIP350.Main.Bridge
