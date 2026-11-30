-- Prove2me | Theorems.hex_eb.hex_e7.Thm_BianchiIX_gaussCode_preimage_open_le
-- name    : BianchiIX.gaussCode_preimage_open_le
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-04T16:00:57.245307+00:00
-- url     : https://prove2.me/theorems/ebe77007-9b2e-4740-881c-adc826e72ba7
-- title:
--   Cylinder bounds control preimages of open sets
-- statement:
--   Let $A=\{1,2,3,\ldots\}$, and let $a=(a_0,a_1,\ldots)\in A^{\mathbb N}$.
--   For $b\in A$, write $g_b(x)=1/(b+x)$. For a finite word $w=(b_0,\ldots,b_{n-1})$,
--   set $G_w=g_{b_0}\circ\cdots\circ g_{b_{n-1}}$, with $G_{\varnothing}$ the identity.
--   Define
--   $$q_n(a)=G_{(a_0,\ldots,a_{n-1})}(0),\qquad
--   \pi(a)=\lim_{n\to\infty}q_n(a),\qquad (\sigma^m a)_j=a_{m+j}.$$
--   The limit exists by the uniform contraction of inverse words. Write
--   $T(x)=1/x-\lfloor1/x\rfloor$ for $x\ne0$ and $T(0)=0$.
--
--   For a finite word $w$ of nonnegative integers, let
--   $$C(w)=G_w((0,1)).$$
--   For these maps on all of $\mathbb R$, the reciprocal uses $0^{-1}=0$.
--   Write $a|_n=(a_0,\ldots,a_{n-1})$. For a set $O\subset\mathbb R$, let
--   $\mathcal F(O)$ consist of the nonempty positive-digit words $w$ such that
--   $C(w)\subset O$ and no proper nonempty prefix $v$ has $C(v)\subset O$.
--
--   Let $(X,\Sigma,\mu)$ be a measure space, let $\nu$ be a Borel measure on
--   $\mathbb R$, and let $a:X\to A^{\mathbb N}$. For a word $w$, put
--   $$E_w=\{x\in X:a(x)|_{|w|}=w\},\qquad f=\pi\circ a.$$
--
--   Suppose $\mu(E_w)\leq\nu(C(w))$ for every nonempty positive-digit word $w$.
--   Then $\mu(f^{-1}(O))\leq\nu(O)$ for every open set $O\subset\mathbb R$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Statistics/GaussCylinders.lean#L155-L178

import Definitions.hex_be.hex_e5.Def_BianchiIX_Statistics_GaussCoding
import Definitions.hex_28.hex_9d.Def_BianchiIX_Statistics_GaussCylinders
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Data.Rat.Floor
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.OrderIsoNat
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Regular

open BianchiIX
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal NNReal

theorem BianchiIX.gaussCode_preimage_open_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν : Measure ℝ) (a : X → ℕ → ℕ+)
    (hbound : ∀ w : List ℕ, w ≠ [] → (∀ k ∈ w, 1 ≤ k) →
      μ {x | digitPrefix (a x) w.length = w} ≤ ν (gaussCylinder w))
    {O : Set ℝ} (hO : IsOpen O) :
    μ ((gaussCode ∘ a) ⁻¹' O) ≤ ν O := by sorry
