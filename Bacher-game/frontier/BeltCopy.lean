import BeltView
import FlowReplay

/-!
A change forces the right bit to agree with its own value one step
earlier. These two propositional proofs use the local rules of BeltView.
CaDiCaL supplied propagation hints. See FlowReplay for the proof builder.
-/
namespace BCert.Late
open Counterflow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem middle (w : Surface) (r : View w 1)
    (changed : ¬ (w.E 0 1 24 ↔ w.E 0 1 22)) :
    w.E 0 1 24 ↔ w.E 0 3 24 := by
  apply Classical.byContradiction
  intro lost
  have a0 := r.main 0 1 22 1 rfl
  have a1 := r.main 0 1 23 1 rfl
  have a2 := r.shut 0 1 23 rfl
  have a3 := r.main 0 1 24 0 rfl
  have a4 := r.main 0 1 24 4 rfl
  have a5 := r.mixed 0 2 21 1 rfl
  have a6 := r.mixed 0 2 21 2 rfl
  have a7 := r.mixed 0 2 22 0 rfl
  have a8 := r.main 0 2 23 1 rfl
  have a9 := r.main 0 2 23 2 rfl
  have a10 := r.main 0 2 23 3 rfl
  have a11 := r.mixed 0 2 23 1 rfl
  have a12 := r.mixed 0 2 23 2 rfl
  have a13 := r.main 0 2 24 0 rfl
  have a14 := r.main 0 2 24 4 rfl
  have a15 := r.shut 1 1 22 rfl
  have a16 := r.main 1 1 23 0 rfl
  have a17 := r.main 1 1 24 2 rfl
  have a18 := r.next 1 2 20 1 rfl
  have a19 := r.next 1 2 21 0 rfl
  have a20 := r.next 1 2 22 1 rfl
  have a21 := r.mixed 1 2 22 1 rfl
  have a22 := r.next 1 2 23 0 rfl
  have a23 := r.mixed 1 2 23 0 rfl
  have a24 := r.main 1 2 24 2 rfl
  have a25 := r.main 1 2 24 3 rfl
  have a26 := r.main 2 1 21 4 rfl
  have a27 := r.mixed 2 1 21 1 rfl
  have a28 := r.mixed 2 1 21 2 rfl
  have a29 := r.main 2 1 22 0 rfl
  have a30 := r.main 2 1 23 1 rfl
  have a31 := r.main 2 1 23 2 rfl
  have a32 := r.main 2 1 23 4 rfl
  have a33 := r.next 2 2 19 1 rfl
  have a34 := r.next 2 2 20 0 rfl
  have a35 := r.shut 2 2 20 rfl
  have a36 := r.next 2 2 21 2 rfl
  have a37 := r.main 2 2 22 1 rfl
  have a38 := r.next 2 2 22 0 rfl
  have a39 := r.shut 2 2 22 rfl
  have a40 := r.main 2 2 23 0 rfl
  have a41 := r.next 2 2 23 2 rfl
  have a42 := r.shut 2 2 23 rfl
  have a43 := r.main 2 2 24 1 rfl
  have a44 := r.shut 2 2 24 rfl
  have a45 := r.main 2 2 25 0 rfl
  have a46 := r.mixed 2 3 23 1 rfl
  have a47 := r.mixed 2 3 23 2 rfl
  have a48 := r.mixed 2 3 24 0 rfl
  have a49 := r.main 2 3 25 2 rfl
  have a50 := r.main 2 3 25 3 rfl
  have a51 := r.mixed 2 3 25 2 rfl
  have a52 := r.main 2 3 26 0 rfl
  have a53 := r.main 2 3 27 2 rfl
  have a54 := r.main 2 4 28 1 rfl
  have a55 := r.next 3 1 20 3 rfl
  have a56 := r.main 3 1 21 4 rfl
  have a57 := r.next 3 1 21 0 rfl
  have a58 := r.mixed 3 1 21 0 rfl
  have a59 := r.mixed 3 1 22 1 rfl
  have a60 := r.mixed 3 1 22 2 rfl
  have a61 := r.wash 3 22 rfl
  have a62 := r.main 3 1 23 0 rfl
  have a63 := r.drift 19 rfl
  have a64 := r.main 3 2 20 1 rfl
  have a65 := r.main 3 2 20 4 rfl
  have a66 := r.next 3 2 20 2 rfl
  have a67 := r.shut 3 2 20 rfl
  have a68 := r.main 3 2 21 0 rfl
  have a69 := r.drift 21 rfl
  have a70 := r.main 3 2 22 2 rfl
  have a71 := r.main 3 2 22 4 rfl
  have a72 := r.next 3 2 22 2 rfl
  have a73 := r.shut 3 2 22 rfl
  have a74 := r.main 3 2 23 0 rfl
  have a75 := r.main 3 2 24 2 rfl
  have a76 := r.shut 3 2 24 rfl
  have a77 := r.main 3 2 25 0 rfl
  have a78 := r.main 3 2 26 2 rfl
  have a79 := r.next 3 3 22 3 rfl
  have a80 := r.next 3 3 23 0 rfl
  have a81 := r.mixed 3 3 23 0 rfl
  have a82 := r.main 3 3 24 1 rfl
  have a83 := r.main 3 3 24 2 rfl
  have a84 := r.main 3 3 24 3 rfl
  have a85 := r.next 3 3 24 1 rfl
  have a86 := r.next 3 3 24 2 rfl
  have a87 := r.mixed 3 3 24 1 rfl
  have a88 := r.mixed 3 3 24 2 rfl
  have a89 := r.main 3 3 25 0 rfl
  have a90 := r.mixed 3 3 25 0 rfl
  have a91 := r.main 3 3 26 2 rfl
  have a92 := r.main 3 3 26 3 rfl
  have a93 := r.mixed 3 3 26 1 rfl
  have a94 := r.mixed 3 3 26 2 rfl
  have a95 := r.mixed 3 3 27 0 rfl
  have a96 := r.main 3 3 28 2 rfl
  have a97 := r.main 3 3 28 3 rfl
  have a98 := r.offD 1 21 rfl
  have a99 := r.offH 1 21 rfl
  have a100 := r.next 4 1 22 0 rfl
  have a101 := r.offE 1 23 rfl
  have a102 := r.invE 2 20 0 rfl
  have a103 := r.offE 2 21 rfl
  have a104 := r.offE 2 23 rfl
  have a105 := r.offE 2 25 rfl
  have a106 := r.offD 3 23 rfl
  have a107 := r.offH 3 23 rfl
  have a108 := r.invH 3 24 1 rfl
  have a109 := r.invD 3 24 0 rfl
  have a110 := r.invH 3 24 0 rfl
  have a111 := r.offE 3 25 rfl
  have a112 := r.offD 3 25 rfl
  have a113 := r.offH 3 25 rfl
  have a114 := r.next 4 3 26 0 rfl
  have a115 := r.offD 3 27 rfl
  have a116 := r.offH 3 27 rfl
  have a117 := r.fixed 1 22 rfl
  have a118 := r.fixed 3 26 rfl
  have a119 : ¬w.E 0 1 24 → ¬w.E 0 1 22 → False := fun n m => changed (iff_of_false n m)
  have a120 : w.E 0 1 24 → w.E 0 3 24 → False := fun n m => lost (iff_of_true n m)
  have a121 : ¬w.E 0 1 24 → ¬w.E 0 3 24 → False := fun n m => lost (iff_of_false n m)
  rebuild_local w r [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, a64, a65, a66, a67, a68, a69, a70, a71, a72, a73, a74, a75, a76, a77, a78, a79, a80, a81, a82, a83, a84, a85, a86, a87, a88, a89, a90, a91, a92, a93, a94, a95, a96, a97, a98, a99, a100, a101, a102, a103, a104, a105, a106, a107, a108, a109, a110, a111, a112, a113, a114, a115, a116, a117, a118, a119, a120, a121]
  "0 0 1 22
0 0 2 22
0 1 1 22
1 1 1 22
0 0 1 23
1 0 1 23
0 0 2 23
0 1 1 23
0 0 1 24
0 0 2 24
0 1 1 24
2 1 2 20
1 0 2 21
2 1 2 21
1 1 2 21
1 0 2 22
2 1 2 22
1 1 2 22
1 0 2 23
0 1 2 23
2 1 2 23
1 1 2 23
0 0 3 24
0 1 2 24
0 2 1 21
1 2 1 21
0 2 1 22
0 2 1 23
2 2 2 19
2 2 2 20
1 2 2 20
2 2 2 21
0 2 2 22
2 2 2 22
1 2 2 22
0 2 2 23
2 2 2 23
1 2 2 23
0 2 2 24
1 2 2 24
0 2 2 25
1 2 3 23
0 2 3 24
1 2 3 24
0 2 3 25
1 2 3 25
0 2 3 26
0 2 3 27
0 2 4 28
2 3 1 20
1 3 1 20
0 3 1 21
2 3 1 21
1 3 1 21
0 3 1 22
1 3 1 22
0 3 1 23
2 3 2 19
0 3 2 20
2 3 2 20
1 3 2 20
0 3 2 21
2 3 2 21
0 3 2 22
2 3 2 22
1 3 2 22
0 3 2 23
0 3 2 24
1 3 2 24
0 3 2 25
0 3 2 26
2 3 3 22
1 3 3 22
0 3 3 23
2 3 3 23
1 3 3 23
0 3 3 24
2 3 3 24
1 3 3 24
0 3 3 25
1 3 3 25
0 3 3 26
1 3 3 26
0 3 3 27
1 3 3 27
0 3 3 28
0 3 4 28
2 4 1 21
1 4 1 21
2 4 1 22
1 4 1 22
0 4 1 23
0 4 2 20
0 4 2 21
0 4 2 23
0 4 2 25
2 4 3 23
1 4 3 23
0 4 3 24
2 4 3 24
1 4 3 24
0 4 3 25
2 4 3 25
1 4 3 25
2 4 3 26
1 4 3 26
2 4 3 27
1 4 3 27
2 5 1 22
2 5 3 26"
  "20 5 1
21 15 9
22 11
23 16 20 8 10 18
24 19 17
25 27 25
26 29 25
27 30 32 34 24 2
28 39 13
29 3 13
30 31 13
31 41 37
32 43 37
33 18 46 12 36 44
34 45 19
35 7
36 14 54 4 6 46
37 15 21
38 59 23
39 26 62 22 28
40 67 33
41 67 35
42 40 72 32 42
43 42 72 74 34 38
44 39 47
45 43 47
46 71 49
47 105 51
48 107 51
49 52 108 48 50 76
50 113 55
51 53 55
52 81 55
53 115 57
54 58 118 56 60
55 61
56 59 63
57 127 65
58 66 128 62 68
59 69
60 70 132 64 68 88
61 67 73
62 75
63 135 77
64 79
65 80 138 76 78 94
66 149 83
67 151 83
68 86 154 156 82 84
69 85 89
70 87 89
71 161 91
72 92 162 88 90 96
73 93 95
74 173 97
75 101 99
76 135 103
77 104 174 98 106
78 106 174 176 100 102
79 179 111
80 181 111
81 109
82 112 182 108 110 140
83 114
84 185 117
85 147 117
86 115 119
87 121
88 122 186 116 120 152
89 124
90 123 127
91 159 127
92 125 129
93 131
94 132 188 126 130 162
95 133 135
96 137
97 138 190 134 136 170
98 139 141
99 145 143
100 148 192 142 150
101 150 192 194 144 146
102 197 153
103 147 153
104 151 153
105 199 155
106 149 155
107 199 157
108 201 157
109 158 202 152 156 172
110 160 204 206 156 158
111 159 163
112 161 163
113 209 165
114 211 165
115 168 212 214 164 166
116 167 171
117 169 171
118 175
119 177
120 178 216 174 180
121 183
122 184 196
123 187
124 189
125 191
126 193
127 195
128 197 201
129 198 200
130 200 196
131 203
132 205
133 207
134 208 218 204 210
135 213
136 215
137 217
138 219
139 16 0
140 17 45
141 16 44"
  "4 16 20 8 18 2 3
4 14 54 4 46 15 16
4 70 132 64 88 39 40
4 80 138 76 94 44 45
4 112 182 110 140 61 62
1 57 63 33
1 119 63 66
1 58 128 127 35 34
1 23 129 18
1 63 129 36
4 122 186 116 152 67 68
1 129 69 72
1 66 133 131 39 38
1 33 134 20
1 35 134 21
1 73 134 41
4 132 188 126 162 73 74
4 138 190 134 170 76 77
3 178 216 180 98 100
3 208 218 210 112 114
2 171 164 116 115 96 97 95
2 163 156 113 112 91 92 90
4 89 82 154 156 49 50 48
1 47 137 136 42 24 25 23
2 45 54 145 14 120 119 0 123 1 17 122
2 42 44 136 42 137 135 145 121 4 23 22 8 11 13
1 25 131 130 5 6 19
1 13 148 135 136 9 10 7
1 44 145 149 121 147 4 12 13
1 54 150 146
1 113 151 30
1 53 151 31
1 81 151 32
3 135 154 201 104 103 107 106 153 61 99 98 88 143 108 102 64 43 56 75 138 37 70 132 83 84 81 79 80 46 144 124 26 29 27 28 57 58 55
1 111 117 59 60 140
1 140 156 101 152 126
1 139 157 78
2 201 135 104 103 107 106 75 88 108 102 64 143 155 138 86 70 132 83 84 81 80 79
1 135 158 154 104 103 111 113 112 107 106 43 75 125 53 159 109 110 85 87 82 143 138 70 71 132 89 90 65 54 51 52 144 46 47 80 81 79
1 170 160 105 158 139
1 164 161 142
1 209 162 93
1 211 162 94
0 163 164 118 141"

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem outer (w : Surface) (r : View w 2)
    (changed : ¬ (w.E 0 1 24 ↔ w.E 0 1 22)) :
    w.E 0 1 24 ↔ w.E 0 3 24 := by
  apply Classical.byContradiction
  intro lost
  have a0 := r.shut 0 1 22 rfl
  have a1 := r.main 0 1 23 0 rfl
  have a2 := r.main 0 1 23 2 rfl
  have a3 := r.shut 0 1 23 rfl
  have a4 := r.main 0 1 24 0 rfl
  have a5 := r.main 0 1 24 2 rfl
  have a6 := r.main 0 1 24 4 rfl
  have a7 := r.mixed 0 2 21 1 rfl
  have a8 := r.mixed 0 2 21 2 rfl
  have a9 := r.mixed 0 2 22 0 rfl
  have a10 := r.main 0 2 23 2 rfl
  have a11 := r.main 0 2 23 3 rfl
  have a12 := r.mixed 0 2 23 1 rfl
  have a13 := r.main 0 2 24 0 rfl
  have a14 := r.main 0 2 24 4 rfl
  have a15 := r.main 1 1 23 4 rfl
  have a16 := r.wash 1 24 rfl
  have a17 := r.next 1 2 20 1 rfl
  have a18 := r.next 1 2 21 0 rfl
  have a19 := r.next 1 2 22 1 rfl
  have a20 := r.shut 1 2 22 rfl
  have a21 := r.next 1 2 23 0 rfl
  have a22 := r.shut 1 2 23 rfl
  have a23 := r.next 2 2 11 1 rfl
  have a24 := r.next 2 2 12 0 rfl
  have a25 := r.shut 2 2 12 rfl
  have a26 := r.next 2 2 13 2 rfl
  have a27 := r.next 2 2 14 0 rfl
  have a28 := r.shut 2 2 14 rfl
  have a29 := r.next 2 2 15 2 rfl
  have a30 := r.next 2 2 16 0 rfl
  have a31 := r.shut 2 2 16 rfl
  have a32 := r.next 2 2 17 2 rfl
  have a33 := r.next 2 2 18 0 rfl
  have a34 := r.shut 2 2 18 rfl
  have a35 := r.next 2 2 19 2 rfl
  have a36 := r.next 2 2 20 0 rfl
  have a37 := r.shut 2 2 20 rfl
  have a38 := r.next 2 2 21 2 rfl
  have a39 := r.next 2 2 22 0 rfl
  have a40 := r.shut 2 2 22 rfl
  have a41 := r.next 2 2 23 2 rfl
  have a42 := r.drift 11 rfl
  have a43 := r.next 3 2 12 2 rfl
  have a44 := r.drift 13 rfl
  have a45 := r.next 3 2 14 2 rfl
  have a46 := r.drift 15 rfl
  have a47 := r.next 3 2 16 2 rfl
  have a48 := r.drift 17 rfl
  have a49 := r.next 3 2 18 2 rfl
  have a50 := r.drift 19 rfl
  have a51 := r.next 3 2 20 2 rfl
  have a52 := r.drift 21 rfl
  have a53 := r.next 3 2 22 2 rfl
  have a54 : ¬w.E 0 1 24 → ¬w.E 0 1 22 → False := fun n m => changed (iff_of_false n m)
  have a55 : w.E 0 1 24 → w.E 0 1 22 → False := fun n m => changed (iff_of_true n m)
  have a56 : w.E 0 1 24 → w.E 0 3 24 → False := fun n m => lost (iff_of_true n m)
  have a57 : ¬w.E 0 1 24 → ¬w.E 0 3 24 → False := fun n m => lost (iff_of_false n m)
  rebuild_local w r [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57]
  "0 0 1 22
1 0 1 22
0 0 2 22
0 0 1 23
1 0 1 23
0 0 2 23
0 1 1 23
0 0 1 24
0 0 2 24
0 1 1 24
2 1 2 20
1 0 2 21
2 1 2 21
1 1 2 21
1 0 2 22
2 1 2 22
1 1 2 22
1 0 2 23
2 1 2 23
1 1 2 23
0 0 3 24
0 1 2 24
2 2 2 11
2 2 2 12
1 2 2 12
2 2 2 13
2 2 2 14
1 2 2 14
2 2 2 15
2 2 2 16
1 2 2 16
2 2 2 17
2 2 2 18
1 2 2 18
2 2 2 19
2 2 2 20
1 2 2 20
2 2 2 21
2 2 2 22
1 2 2 22
2 2 2 23
2 3 2 11
2 3 2 12
2 3 2 13
2 3 2 14
2 3 2 15
2 3 2 16
2 3 2 17
2 3 2 18
2 3 2 19
2 3 2 20
2 3 2 21
2 3 2 22"
  "20 3
21 6 12 0 2 10
22 1 7
23 9
24 14 18 6 8 16
25 7 15
26 17 15
27 25 23
28 27 23
29 28 30 32 22 4
30 5 11
31 29 11
32 37 35
33 16 42 10 34 40
34 41 17
35 43 13
36 19
37 71 21
38 24 74 20 26
39 77 31
40 33
41 36 80 30 38
42 39
43 83 45
44 46 84 44 48
45 49
46 47 51
47 52 88 50 54
48 55
49 53 57
50 58 92 56 60
51 61
52 59 63
53 64 96 62 66
54 67
55 65 69
56 70 100 68 72
57 73
58 71 75
59 76 104 74 78
60 79
61 77 81
62 82
63 83 85
64 86
65 87 89
66 90
67 91 93
68 94
69 95 97
70 98
71 99 101
72 102
73 103 105
74 14 0
75 15 1
76 15 41
77 14 40"
  "4 6 12 0 10 0 1
4 14 18 6 16 3 4
1 45 42 23
1 85 42 43
1 46 61 60 25 24
1 51 62 26
1 89 44 45
1 52 64 63 28 27
1 57 65 29
1 93 46 47
1 58 67 66 31 30
1 63 68 32
1 97 48 49
1 64 70 69 34 33
1 69 71 35
1 101 50 51
1 70 73 72 37 36
1 21 74 17
1 75 74 38
1 105 52 53
1 76 77 76 40 39
1 31 78 19
1 81 78 41
1 36 80 79 22 21
1 35 81 12
2 14 16 16 59 54 2
1 41 14 56 83
1 14 84 57
1 7 85 5
1 17 85 6
1 1 85 55
1 23 76 75 7 8 18
1 11 89 79 20 10 11 9
1 12 90 88 86 58
1 42 90 87 82 84 13
0 92 91 15"

#print axioms middle
#print axioms outer
end BCert.Late
