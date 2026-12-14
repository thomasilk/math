import Questions
import MathLab.GridMesh

namespace Proof
open MathLab.Grid

theorem local_cell : Questions.Cell := by
  intro R α A β a b z h
  exact (Weighted.below h).cell

theorem fourth : Questions.Fourth := by
  intro R α A β N h
  exact (Weighted.below h).fourth

theorem eventual : Questions.Eventual := by
  intro R α A β h
  exact Weighted.eventually_fourth h

theorem sharp : Questions.Sharp := Example.sharp

theorem mesh : Questions.Mesh := fun _ h₁ hm hu => mesh_iff h₁ hm hu

end Proof

#print axioms Proof.local_cell
#print axioms Proof.fourth
#print axioms Proof.eventual
#print axioms Proof.sharp
#print axioms Proof.mesh
