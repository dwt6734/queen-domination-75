import Queen75.ThirdEvenSound
import Queen75.ThirdEvenData28
import Queen75.ThirdEvenData30
import Queen75.ThirdEvenData32
import Queen75.ThirdEvenData34
import Queen75.ThirdEvenData36

/-!
# Part III. Exclusion of the even-centred case

The two absolute extremes are selected from the actual vacancy list.
For every possible outer radius the witness table covers those
extremes. Its entries need only certify integer inequalities.
-/
namespace Queen75.Third

variable {qs : List Cell} {i j : Nat} {a q h A : Int}

theorem Band.reject (d : Band qs i j a q h A) : False := by
  have ck : Checked A.toNat := by
    have p := d.range
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with e|e|e|e|e <;> rw [e]
    · exact checked28
    · exact checked30
    · exact checked32
    · exact checked34
    · exact checked36
  obtain ⟨c,ok,st,sr⟩ := d.trial ck
  exact c.excludes d ok st sr

theorem Start.reject_even (b : Start qs i j a) (ev : EvenType qs i j a) : False := by
  obtain ⟨q,h,A,d⟩ := b.band ev
  exact d.reject

end Queen75.Third
