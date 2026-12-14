import Questions
import MathLab.PeakSpectrum

namespace Proof
open MathLab.Sampling

theorem transfer : Questions.Transfer := by
  intro R p c S B β b η K
  exact MathLab.Sampling.transfer

theorem samples : Questions.Samples := by
  intro R p c S β η K
  exact sparse_iff

theorem powers : Questions.Powers := by
  intro R p c β d hs hh hr hp hβ hβ' hdet hd
  exact powers_iff hs hh hr hp hβ hβ' hdet hd

theorem critical : Questions.Critical := by
  intro R p a S η K
  exact critical_peak

theorem off_line : Questions.OffLine := by
  intro R p c S η K
  exact unbounded_peaks

end Proof

#print axioms Proof.transfer
#print axioms Proof.samples
#print axioms Proof.powers
#print axioms Proof.critical
#print axioms Proof.off_line
