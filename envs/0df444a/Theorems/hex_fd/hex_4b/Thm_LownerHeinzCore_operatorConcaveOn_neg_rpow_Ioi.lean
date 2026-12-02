-- Prove2me | Theorems.hex_fd.hex_4b.Thm_LownerHeinzCore_operatorConcaveOn_neg_rpow_Ioi
-- name    : LownerHeinzCore.operatorConcaveOn_neg_rpow_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:44.905963+00:00
-- url     : https://prove2.me/theorems/fd4b0ea4-52a9-5618-ab93-96e66958b2fe
-- title:
--   Lowner Heinz Core: operator Concave On neg rpow Ioi
-- statement:
--   Concavity of sign-reversed negative powers
--   (Carlen 2010, Theorem 2.6, first clause; proof using Lemma 2.8, formula (2.5))
--
--   For $-1 \leq p \leq 0$, the
--   function $f(t)=-t^p$ is operator concave.
--   \emph{Lean deviation}: stated as $x \mapsto -x^p$ operator concave on $(0,\infty)$ in the
--   sense of `OperatorConcaveOn`, over a unital $C^*$-algebra rather than matrices.
--
--   Proof: Carlen (2010), proof of Theorem 2.6: for $-1<p<0$, formula (2.5) writes $A^p$ as
--   a positive weighted integral of $(t+A)^{-1}$. Since Lemma 2.7 gives
--   $A \mapsto -(t+A)^{-1}$ operator concave, positive weighted sums show that
--   $A \mapsto -A^p$ is operator concave; the endpoint cases are supplied by Lemma 2.7 and
--   triviality.
--   \emph{Lean deviation}: the formal proof shows the equivalent convexity of $x^p$ for
--   negative $p$ by setting $r=-p$, using the $0 \leq r \leq 1$ concavity theorem
--   `operatorConcaveOn_rpow_Ici` for $x^r$, then applying reciprocal antitonicity and convexity
--   from `one_div_operatorAntitoneOn_Ioi` and `operatorConvexOn_one_div_Ioi`.
--
--   Source: this paper, arXiv:2607.05492v1, formalization of the main results in §3 (no individual paper
--   theorem number is assigned).
--   Source: Eric Carlen, "Trace Inequalities and Quantum Entropy: An Introductory Course",
--   Contemporary Mathematics 529 (2010), 73–140, Theorem 2.6. Correspondence restricted to the exponent
--   range and domain of this declaration.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L197-L256
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/NegPow.lean#L197-L256

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]

theorem LownerHeinzCore.operatorConcaveOn_neg_rpow_Ioi : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorConcaveOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by sorry
