module

public import Bounded.Core

@[expose] public section

namespace Local1093
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- 240 residue paths
theorem bound201 {n : ℕ} (h : 2*201 ≤ n) (g : Good 201 n) : 1000000000 < n-201 :=
  cleared (cs := [⟨2,1,1⟩, ⟨101,1,51⟩, ⟨7,1,6⟩, ⟨29,1,4⟩, ⟨17,1,9⟩, ⟨41,1,39⟩, ⟨103,1,54⟩]) (last := [⟨109,1,0⟩, ⟨3,5,0⟩, ⟨2,7,0⟩]) (by decide +kernel) h g

-- 240 residue paths
theorem bound202 {n : ℕ} (h : 2*202 ≤ n) (g : Good 202 n) : 1000000000 < n-202 :=
  cleared (cs := [⟨7,1,1⟩, ⟨29,1,25⟩, ⟨2,2,3⟩, ⟨17,1,4⟩, ⟨41,1,22⟩, ⟨103,1,49⟩, ⟨23,1,7⟩]) (last := [⟨107,1,0⟩, ⟨109,1,0⟩, ⟨2,7,0⟩]) (by decide +kernel) h g

-- 216 residue paths
theorem bound203 {n : ℕ} (h : 2*203 ≤ n) (g : Good 203 n) : 1000000000 < n-203 :=
  cleared (cs := [⟨2,2,1⟩, ⟨3,1,1⟩, ⟨17,1,10⟩, ⟨41,1,40⟩, ⟨103,1,54⟩, ⟨23,1,6⟩, ⟨53,1,1⟩]) (last := [⟨107,1,0⟩, ⟨3,5,0⟩, ⟨2,8,0⟩]) (by decide +kernel) h g

-- 360 residue paths
theorem bound204 {n : ℕ} (h : 2*204 ≤ n) (g : Good 204 n) : 1000000000 < n-204 :=
  cleared (cs := [⟨5,1,1⟩, ⟨41,1,33⟩, ⟨103,1,102⟩, ⟨3,2,1⟩, ⟨23,1,18⟩, ⟨2,4,13⟩, ⟨19,1,9⟩]) (last := [⟨107,1,0⟩, ⟨53,1,0⟩, ⟨3,5,0⟩]) (by decide +kernel) h g

-- 432 residue paths
theorem bound205 {n : ℕ} (h : 2*205 ≤ n) (g : Good 205 n) : 1000000000 < n-205 :=
  cleared (cs := [⟨2,1,1⟩, ⟨103,1,52⟩, ⟨3,2,8⟩, ⟨23,1,5⟩, ⟨13,1,7⟩, ⟨19,1,10⟩, ⟨107,1,48⟩]) (last := [⟨71,1,0⟩, ⟨109,1,0⟩, ⟨3,5,0⟩]) (by decide +kernel) h g

-- 504 residue paths
theorem bound206 {n : ℕ} (h : 2*206 ≤ n) (g : Good 206 n) : 1000000000 < n-206 :=
  cleared (cs := [⟨3,2,1⟩, ⟨23,1,18⟩, ⟨2,4,15⟩, ⟨13,1,4⟩, ⟨19,1,10⟩, ⟨53,1,6⟩, ⟨71,1,69⟩]) (last := [⟨107,1,0⟩, ⟨109,1,0⟩]) (by decide +kernel) h g

-- 360 residue paths
theorem bound207 {n : ℕ} (h : 2*207 ≤ n) (g : Good 207 n) : 1000000000 < n-207 :=
  cleared (cs := [⟨2,4,1⟩, ⟨13,1,9⟩, ⟨11,1,10⟩, ⟨19,1,12⟩, ⟨7,1,4⟩, ⟨53,1,12⟩, ⟨71,1,2⟩]) (last := [⟨107,1,0⟩, ⟨3,5,0⟩, ⟨5,2,0⟩]) (by decide +kernel) h g

-- 480 residue paths
theorem bound208 {n : ℕ} (h : 2*208 ≤ n) (g : Good 208 n) : 1000000000 < n-208 :=
  cleared (cs := [⟨11,1,1⟩, ⟨19,1,7⟩, ⟨5,1,4⟩, ⟨7,1,4⟩, ⟨53,1,1⟩, ⟨71,1,69⟩, ⟨107,1,66⟩]) (last := [⟨109,1,0⟩, ⟨2,8,0⟩, ⟨3,1,0⟩]) (by decide +kernel) h g

-- 360 residue paths
theorem bound209 {n : ℕ} (h : 2*209 ≤ n) (g : Good 209 n) : 1000000000 < n-209 :=
  cleared (cs := [⟨2,1,1⟩, ⟨3,1,2⟩, ⟨5,1,1⟩, ⟨7,1,4⟩, ⟨53,1,26⟩, ⟨71,1,25⟩, ⟨107,1,52⟩, ⟨43,1,18⟩]) (last := [⟨109,1,0⟩, ⟨3,3,0⟩]) (by decide +kernel) h g

-- 960 residue paths
theorem bound210 {n : ℕ} (h : 2*210 ≤ n) (g : Good 210 n) : 1000000000 < n-210 :=
  cleared (cs := [⟨53,1,1⟩, ⟨71,1,67⟩, ⟨107,1,6⟩, ⟨43,1,39⟩, ⟨109,1,73⟩]) (last := [⟨73,1,0⟩, ⟨3,5,0⟩, ⟨2,7,0⟩]) (by decide +kernel) h g

-- 120 residue paths
theorem bound211 {n : ℕ} (h : 2*211 ≤ n) (g : Good 211 n) : 1000000000 < n-211 :=
  cleared (cs := [⟨2,2,1⟩, ⟨53,1,40⟩, ⟨71,1,70⟩, ⟨107,1,55⟩, ⟨43,1,42⟩, ⟨3,3,17⟩]) (last := [⟨109,1,0⟩, ⟨2,7,0⟩]) (by decide +kernel) h g

-- 180 residue paths
theorem bound212 {n : ℕ} (h : 2*212 ≤ n) (g : Good 212 n) : 1000000000 < n-212 :=
  cleared (cs := [⟨3,1,1⟩, ⟨71,1,24⟩, ⟨107,1,106⟩, ⟨43,1,1⟩, ⟨31,1,28⟩, ⟨109,1,92⟩]) (last := [⟨73,1,0⟩, ⟨61,1,0⟩]) (by decide +kernel) h g

-- 180 residue paths
theorem bound213 {n : ℕ} (h : 2*213 ≤ n) (g : Good 213 n) : 1000000000 < n-213 :=
  cleared (cs := [⟨2,1,1⟩, ⟨107,1,54⟩, ⟨43,1,42⟩, ⟨3,3,16⟩, ⟨109,1,71⟩, ⟨73,1,50⟩]) (last := [⟨113,1,0⟩, ⟨7,3,0⟩, ⟨2,5,0⟩]) (by decide +kernel) h g

-- 120 residue paths
theorem bound214 {n : ℕ} (h : 2*214 ≤ n) (g : Good 214 n) : 1000000000 < n-214 :=
  cleared (cs := [⟨5,1,1⟩, ⟨43,1,26⟩, ⟨3,3,26⟩, ⟨31,1,4⟩, ⟨109,1,27⟩, ⟨73,1,29⟩]) (last := [⟨113,1,0⟩, ⟨2,3,0⟩, ⟨2,5,0⟩]) (by decide +kernel) h g

-- 168 residue paths
theorem bound215 {n : ℕ} (h : 2*215 ≤ n) (g : Good 215 n) : 1000000000 < n-215 :=
  cleared (cs := [⟨2,3,1⟩, ⟨3,3,17⟩, ⟨31,1,30⟩, ⟨109,1,58⟩, ⟨73,1,22⟩, ⟨37,1,18⟩]) (last := [⟨17,2,0⟩, ⟨3,5,0⟩]) (by decide +kernel) h g

-- 180 residue paths
theorem bound216 {n : ℕ} (h : 2*216 ≤ n) (g : Good 216 n) : 1000000000 < n-216 :=
  cleared (cs := [⟨7,1,1⟩, ⟨31,1,9⟩, ⟨109,1,108⟩, ⟨73,1,1⟩, ⟨17,1,4⟩, ⟨37,1,5⟩]) (last := [⟨3,5,0⟩, ⟨2,8,0⟩, ⟨2,4,0⟩]) (by decide +kernel) h g

-- 360 residue paths
theorem bound217 {n : ℕ} (h : 2*217 ≤ n) (g : Good 217 n) : 1000000000 < n-217 :=
  cleared (cs := [⟨2,1,1⟩, ⟨109,1,55⟩, ⟨73,1,72⟩, ⟨17,1,9⟩, ⟨37,1,6⟩, ⟨113,1,67⟩]) (last := [⟨3,5,0⟩, ⟨2,8,0⟩, ⟨11,2,0⟩, ⟨5,2,0⟩]) (by decide +kernel) h g

-- 576 residue paths
theorem bound218 {n : ℕ} (h : 2*218 ≤ n) (g : Good 218 n) : 1000000000 < n-218 :=
  cleared (cs := [⟨3,1,1⟩, ⟨73,1,49⟩, ⟨11,1,10⟩, ⟨13,1,10⟩, ⟨17,1,6⟩, ⟨37,1,9⟩, ⟨113,1,97⟩]) (last := [⟨2,8,0⟩, ⟨3,5,0⟩, ⟨5,2,0⟩]) (by decide +kernel) h g

-- 420 residue paths
theorem bound219 {n : ℕ} (h : 2*219 ≤ n) (g : Good 219 n) : 1000000000 < n-219 :=
  cleared (cs := [⟨5,1,1⟩, ⟨11,1,9⟩, ⟨13,1,9⟩, ⟨17,1,1⟩, ⟨37,1,2⟩, ⟨2,5,23⟩, ⟨113,1,12⟩]) (last := [⟨3,5,0⟩, ⟨79,1,0⟩, ⟨2,8,0⟩]) (by decide +kernel) h g

-- 480 residue paths
theorem bound220 {n : ℕ} (h : 2*220 ≤ n) (g : Good 220 n) : 1000000000 < n-220 :=
  cleared (cs := [⟨13,1,1⟩, ⟨17,1,4⟩, ⟨3,1,2⟩, ⟨37,1,12⟩, ⟨2,5,27⟩, ⟨5,2,3⟩, ⟨113,1,54⟩]) (last := [⟨3,5,0⟩, ⟨2,8,0⟩, ⟨47,1,0⟩, ⟨5,3,0⟩]) (by decide +kernel) h g

theorem bounded_thm {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (h : 2*k ≤ n) (g : Good k n) : 1000000000 < n-k := by
  have hc : k = 201 ∨ k = 202 ∨ k = 203 ∨ k = 204 ∨ k = 205 ∨ k = 206 ∨ k = 207 ∨ k = 208 ∨ k = 209 ∨ k = 210 ∨ k = 211 ∨ k = 212 ∨ k = 213 ∨ k = 214 ∨ k = 215 ∨ k = 216 ∨ k = 217 ∨ k = 218 ∨ k = 219 ∨ k = 220 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound201 h g
  · exact bound202 h g
  · exact bound203 h g
  · exact bound204 h g
  · exact bound205 h g
  · exact bound206 h g
  · exact bound207 h g
  · exact bound208 h g
  · exact bound209 h g
  · exact bound210 h g
  · exact bound211 h g
  · exact bound212 h g
  · exact bound213 h g
  · exact bound214 h g
  · exact bound215 h g
  · exact bound216 h g
  · exact bound217 h g
  · exact bound218 h g
  · exact bound219 h g
  · exact bound220 h g

theorem exclusion_thm {k n : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220) (hb : n ≤ k + 1000000000) :
    (k,n) ∉ Target := by
  intro ht
  have hh := bounded_thm lo hi ht.1 ht.2.2
  omega

theorem excludedPositions_thm {k n i : ℕ} (lo : 201 ≤ k) (hi : k ≤ 220)
    (hn : 2*k ≤ n) (hg : Good k n) (hi' : i < k) (hc : cap k i ≤ 1000000000) :
    n-i ∉ Nat.smoothNumbers (k+1) := by
  intro hs
  have hd := (smooth_iff (by omega) hg hi').mp hs
  have hp : 0 < cap k i := Nat.mul_pos (Nat.choose_pos hi'.le) (by omega)
  have := Nat.le_of_dvd hp hd
  have := bounded_thm lo hi hn hg
  omega
end Local1093

end
