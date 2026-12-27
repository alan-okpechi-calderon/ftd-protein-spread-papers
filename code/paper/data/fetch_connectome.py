"""Download the HCP DK-82 group structural connectome used in both papers.

The matrix and labels are distributed with the ENIGMA Toolbox (Lariviere et al. 2021),
derived from Human Connectome Project data (Van Essen et al. 2013). They are not copied
into this repository; this script fetches them from the ENIGMA Toolbox repository at a
pinned commit and saves them here as hcp_dk82_struct.csv and hcp_dk82_labels.csv.
Use of the data is subject to the ENIGMA Toolbox and HCP terms.
"""
import os, urllib.request
COMMIT = "4f4ff060aed4ce66e181988116385d5a21b47cd8"
BASE = f"https://raw.githubusercontent.com/MICA-MNI/ENIGMA/{COMMIT}/enigmatoolbox/datasets/matrices/hcp_connectivity/"
FILES = {"strucMatrix_with_sctx.csv": "hcp_dk82_struct.csv", "strucLabels_with_sctx.csv": "hcp_dk82_labels.csv"}
here = os.path.dirname(os.path.abspath(__file__))
for src, dst in FILES.items():
    urllib.request.urlretrieve(BASE + src, os.path.join(here, dst))
    print("saved", dst)
