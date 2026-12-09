SELECT id, amount::numeric(12, 2) AS a FROM orders WHERE status ILIKE 'paid%'
