-- Prove2me | Theorems.hex_f2.hex_7a.Thm_YangMills_SpectralAudit_PvmBridge_inner_integral_nonnegativeLaplaceKernel_self
-- name    : YangMills.SpectralAudit.PvmBridge.inner_integral_nonnegativeLaplaceKernel_self
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:07:12.448488+00:00
-- url     : https://prove2.me/theorems/f27a8888-373b-5721-8c3a-2b9b874db25c
-- title:
--   Laplace diagonal of a nonnegative-sector spectral integral
-- statement:
--   Let $H$ be a complex Hilbert space and let $P$ be a real projection-valued measure on $H$. For $x\in H$, write $\nu_x$ for its scalar spectral measure, and suppose $\nu_x((-\infty,0))=0$. For $t\ge0$, define the bounded cutoff Laplace kernel $$k_t(r)=\begin{cases}e^{-tr},&r\ge0,\\0,&r<0.\end{cases}$$
--
--   The theorem identifies the diagonal matrix coefficient of the bounded spectral integral of $k_t$ with the real Laplace diagonal: $$\left\langle x,\left(\int k_t\,dP\right)x\right\rangle =\left(\mathcal L_{\nu_x}(t):\mathbb C\right),\qquad \mathcal L_{\nu_x}(t)=\int_{\mathbb R}e^{-tr}\,d\nu_x(r).$$
--
--   Null negative spectrum is used only as an almost-everywhere hypothesis on the scalar measure. The operator on the left is the bounded spectral integral of the cutoff kernel, not yet an independently constructed physical transfer semigroup.
-- source:
--   Local specialization of Ezzeri Esa, lean-spectral-theory, theorem `PVM.inner_integral_self`: https://github.com/savarin/lean-spectral-theory/blob/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM/Unbounded.lean#L175-L181 . The nonnegative indicator cutoff, its boundedness/measurability interface, and passage to the existing finite-measure `diagonalLaplace` are the local adapter; they are not stated as a theorem in that source.

import Definitions.hex_d5.hex_8b.Def_YangMills_Pvm_Laplace_Defs
import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
import Theorems.hex_dc.hex_0d.Thm_PVM_inner_integral_self

open MeasureTheory Set
open YangMills.SpectralAudit YangMills.SpectralAudit.PvmBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem YangMills.SpectralAudit.PvmBridge.inner_integral_nonnegativeLaplaceKernel_self [CompleteSpace E]
    (E_pvm : PVM E) (x : E) {t : ℝ} (ht : 0 ≤ t)
    (hsupport : E_pvm.scalarMeasure x (Iio 0) = 0) :
    @inner ℂ E _ x
        (E_pvm.integral (nonnegativeLaplaceKernel t)
          (measurable_nonnegativeLaplaceKernel t)
          ⟨1, norm_nonnegativeLaplaceKernel_le_one ht⟩ x) =
      (diagonalLaplace (E_pvm.scalarMeasure x) t : ℂ) := by sorry
